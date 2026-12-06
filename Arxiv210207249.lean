module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.TietzeExtension

/-!
# Effectual Topological Complexity of Antipodal Spheres (arXiv:2102.07249)

We prove the conjecture of Cadavid-Aguilar, Gonzalez, Gutierrez, and Ipanaque-Zapata
(`arXiv:2102.07249`, *J. Topol. Anal.* 16 (2024), 53--70, Section 5): for every `n >= 1`, the
reduced effectual topological complexity of the `n`-sphere with its antipodal involution is `n`
for `n ∈ {1, 3, 7}` and `n + 1` otherwise. We construct self-contained complex `K`-theory for
compact Hausdorff spaces with Atiyah--Bott periodicity, cyclic-tensor Adams operations `ψ², ψ³`,
the Adams--Atiyah Hopf invariant one theorem, analytic odd `K`-degree via `C¹` Sard regularity, a
twisted James--Thomas bidegree obstruction, and explicit geodesic and Cayley--Dickson planners.
-/

namespace Arxiv210207249

/-! ## Section 1: Matrix Operations, Idempotent Bundles, `KGrp`, and Pair Exactness -/

noncomputable section
open Quotient (ind inductionOn inductionOn₂ sound)
open Matrix Finset Set Filter Metric
open scoped unitInterval Matrix.Norms.Operator
open Equiv (symm_apply_apply apply_symm_apply)

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private abbrev CMat (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ
private abbrev SqMat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private def pFst : C(X × Y, X) := ⟨Prod.fst, continuous_fst⟩
private def pSnd : C(X × Y, Y) := ⟨Prod.snd, continuous_snd⟩
private def toCM (e : X ≃ₜ Y) : C(X, Y) := ⟨e, e.2⟩
private lemma cEntry {α β : Type} {M : X → Matrix α β ℂ} (h : Continuous M) (i : α) (j : β) :
    Continuous fun x => M x i j := (continuous_apply j).comp ((continuous_apply i).comp h)
private lemma cMatMul {α β γ : Type} [Fintype β] {A : X → Matrix α β ℂ} {B : X → Matrix β
    γ ℂ} (hA : Continuous A) (hB : Continuous B) : Continuous fun x => A x * B x :=
  continuous_matrix fun i j => by simp only [mul_apply]; fun_prop
private def mRectSum {m₁ m₂ n₁ n₂ : ℕ} (A : CMat m₁ n₁) (B : CMat m₂ n₂) : CMat (m₁ + m₂) (n₁ +
    n₂) := reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)
private abbrev mDsum {m n : ℕ} (A : SqMat m) (B : SqMat n) : SqMat (m + n) := mRectSum A B
private lemma matRectDsum_mul {m₁ m₂ k₁ k₂ n₁ n₂ : ℕ} (A₁ : CMat m₁ k₁) (B₁ : CMat m₂ k₂) (A₂ : CMat
    k₁ n₁) (B₂ : CMat k₂ n₂) : mRectSum A₁ B₁ * mRectSum A₂ B₂ = mRectSum (A₁ * A₂) (B₁ *
    B₂) := by
  simp [mRectSum, submatrix_mul_equiv, fromBlocks_multiply]
private lemma matDsum_mul {m n : ℕ} (A₁ A₂ : SqMat m) (B₁ B₂ : SqMat n) : mDsum A₁ B₁ * mDsum A₂
    B₂ = mDsum (A₁ * A₂) (B₁ * B₂) := matRectDsum_mul A₁ B₁ A₂ B₂
private lemma matDsum_one (m n : ℕ) : mDsum (1 : SqMat m) (1 : SqMat n) = 1 := ext fun i j => by
  simp only [mRectSum, reindex_apply, submatrix_apply, one_apply, ←
    finSumFinEquiv.symm.apply_eq_iff_eq]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp [one_apply]
private lemma reindex_fromBlocks_mul {m : ℕ} (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : SqMat m) : reindex
    finSumFinEquiv finSumFinEquiv (fromBlocks A₁ B₁ C₁ D₁) *
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks A₂ B₂ C₂ D₂) =
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks A₁ B₁ C₁ D₁ * fromBlocks A₂ B₂ C₂ D₂) := by
  simp [submatrix_mul_equiv]
private lemma cont_blocks {m₁ m₂ n₁ n₂ : ℕ} {A : X → CMat m₁ n₁} {B : X → CMat m₁ n₂} {C :
    X → CMat m₂ n₁} {D : X → CMat m₂ n₂} (hA : Continuous A) (hB : Continuous B) (hC : Continuous C)
    (hD : Continuous D) : Continuous fun x =>
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks (A x) (B x) (C x) (D x)) :=
  continuous_matrix fun i j => by
    cases h1 : finSumFinEquiv.symm i <;> cases h2 : finSumFinEquiv.symm j <;> simp
      only [reindex_apply, submatrix_apply, h1, h2] <;> dsimp <;> fun_prop
private lemma cont_rectDsum {m₁ m₂ n₁ n₂ : ℕ} {A : X → CMat m₁ n₁} {B : X → CMat m₂ n₂} (hA
    : Continuous A) (hB : Continuous B) : Continuous fun x => mRectSum (A x) (B x) :=
  cont_blocks hA continuous_const continuous_const hB
private def colJoin {m₁ m₂ n : ℕ} (A : CMat m₁ n) (B : CMat m₂ n) : CMat (m₁ + m₂) n := fun i j =>
    (finSumFinEquiv.symm i).casesOn (A · j) (B · j)
private def rowJoin {n m₁ m₂ : ℕ} (A : CMat n m₁) (B : CMat n m₂) : CMat n (m₁ + m₂) := fun i j =>
    (finSumFinEquiv.symm j).casesOn (A i ·) (B i ·)
private lemma rowJoin_mul_colJoin {n m₁ m₂ k : ℕ} (A₁ : CMat n m₁) (B₁ : CMat n m₂) (A₂ : CMat m₁ k)
    (B₂ : CMat m₂ k) : rowJoin A₁ B₁ * colJoin A₂ B₂ = A₁ * A₂ + B₁ * B₂ := ext fun _ _ => by
  simp [mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, rowJoin, colJoin]
private lemma colJoin_mul_rowJoin {m₁ m₂ k n₁ n₂ : ℕ} (A₁ : CMat m₁ k) (B₁ : CMat m₂ k) (A₂ : CMat k
    n₁) (B₂ : CMat k n₂) : colJoin A₁ B₁ * rowJoin A₂ B₂ =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks (A₁ * A₂) (A₁ * B₂) (B₁ * A₂) (B₁ * B₂)) :=
  ext fun i j => by
    obtain ⟨_ | _, rfl⟩ := finSumFinEquiv.surjective i <;>
      obtain ⟨_ | _, rfl⟩ := finSumFinEquiv.surjective j <;> simp [mul_apply, colJoin, rowJoin]
private def matRectKron {m₁ m₂ n₁ n₂ : ℕ} (A : CMat m₁ n₁) (B : CMat m₂ n₂) : CMat (m₁ * m₂) (n₁ *
    n₂) := fun i j =>
  A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 * B (finProdFinEquiv.symm i).2
    (finProdFinEquiv.symm j).2
private lemma matRectKron_mul {m₁ m₂ k₁ k₂ n₁ n₂ : ℕ} (A₁ : CMat m₁ k₁) (B₁ : CMat m₂ k₂) (A₂ : CMat
    k₁ n₁) (B₂ : CMat k₂ n₂) : matRectKron A₁ B₁ * matRectKron A₂ B₂ = matRectKron (A₁ * A₂) (B₁ *
    B₂) := ext fun _ _ => by
  simp only [matRectKron, mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, sum_mul_sum,
    symm_apply_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
private def matL1 {n : ℕ} (A : SqMat n) : ℝ := ∑ i, ∑ j, ‖A i j‖
private lemma matL1_nonneg {n : ℕ} (A : SqMat n) : 0 ≤ matL1 A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
private lemma continuous_matL1 {n : ℕ} : Continuous (matL1 (n := n)) := by unfold matL1; fun_prop
private lemma isUnit_one_sub_of_lt {n : ℕ} {D : SqMat n} (hD : matL1 D < 1) : IsUnit (1 -
    D) := isUnit_one_sub_of_norm_lt_one <| lt_of_le_of_lt (by
    rw [linfty_opNorm_def, matL1]
    simpa using NNReal.coe_le_coe.mpr (univ.sup_le fun i _ =>
      single_le_sum (f := fun k => ∑ j, ‖D k j‖₊) (fun _ _ => by positivity) (mem_univ i))) hD
private lemma matL1_mul_le {n : ℕ} (A B : SqMat n) : matL1 (A * B) ≤ matL1 A * matL1 B := by
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => (norm_sum_le univ _).trans
    (sum_le_sum fun k _ => (norm_mul (A i k) (B k j)).le)).trans ?_
  simp_rw [sum_comm (f := fun j k => ‖A _ k‖ * ‖B k j‖), ← mul_sum, matL1, sum_mul]
  exact sum_le_sum fun _ _ => sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (single_le_sum (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ k)) (norm_nonneg _)
private def matNeumann {n : ℕ} (D : SqMat n) : SqMat n := Ring.inverse (1 - D)
private lemma matNeumann_one_sub_mul {n : ℕ} {D : SqMat n} (hD : matL1 D < 1) : (1 - D) * matNeumann
    D = 1 := Ring.mul_inverse_cancel _ (isUnit_one_sub_of_lt hD)
private lemma matNeumann_comm {n : ℕ} {D P : SqMat n} (hD : matL1 D < 1) (hc : P * D = D * P) : P *
    matNeumann D = matNeumann D * P := by
  rw [← one_mul (P * _), ← Ring.inverse_mul_cancel (1 - D) (isUnit_one_sub_of_lt hD),
    mul_assoc, ← mul_assoc _ P,
    show (1 - D) * P = P * (1 - D) by simp [sub_mul, mul_sub, hc], mul_assoc P,
    matNeumann_one_sub_mul hD, mul_one]; rfl
private structure KBundle (X : Type) [TopologicalSpace X] where
  n : ℕ
  P : X → SqMat n
  cont : Continuous P
  idem : ∀ x, P x * P x = P x
private def KIso (E F : KBundle X) : Prop :=
  ∃ (A : X → CMat F.n E.n) (B : X → CMat E.n F.n), Continuous A ∧ Continuous B ∧ (∀ x, A x = F.P x *
    A x * E.P x) ∧ (∀ x, B x = E.P x * B x * F.P x) ∧ (∀ x, B x * A x = E.P x) ∧ (∀ x, A x * B x =
    F.P x)
private lemma KIso.of_raw {E F : KBundle X} (A : X → CMat F.n E.n) (B : X → CMat E.n F.n) (hA
    : Continuous A) (hB : Continuous B) (hFA : ∀ x, F.P x * A x = A x) (hAE : ∀ x, A x * E.P x = A
    x) (hEB : ∀ x, E.P x * B x = B x) (hBF : ∀ x, B x * F.P x = B x) (hBA : ∀ x, B x * A x = E.P x)
    (hAB : ∀ x, A x * B x = F.P x) : KIso E F :=
  ⟨A, B, hA, hB, fun x => by rw [hFA, hAE], fun x => by rw [hEB, hBF], hBA, hAB⟩
private lemma KIso.refl (E : KBundle X) : KIso E E :=
  ⟨E.P, E.P, E.cont, E.cont, fun x => by simp [E.idem], fun x => by simp [E.idem], E.idem, E.idem⟩
private lemma KIso.symm {E F : KBundle X} : KIso E F → KIso F E
  | ⟨A, B, hA, hB, h1, h2, h3, h4⟩ => ⟨B, A, hB, hA, h2, h1, h4, h3⟩
private lemma idem_left_absorb {m n : ℕ} {P : SqMat m} {Q : SqMat n} {A : CMat m n} (hP : P * P = P)
    (hA : A = P * A * Q) : P * A = A := by
  nth_rw 1 [hA]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, ← hA]
private lemma idem_right_absorb {m n : ℕ} {P : SqMat m} {Q : SqMat n} {A : CMat m n} (hQ : Q * Q =
    Q) (hA : A = P * A * Q) : A * Q = A := by
  nth_rw 1 [hA]; rw [Matrix.mul_assoc, hQ, ← hA]
private lemma KIso.trans {E F G : KBundle X} : KIso E F → KIso F G → KIso E G
  | ⟨A₁, B₁, hA₁, hB₁, pA₁, pB₁, ba₁, ab₁⟩, ⟨A₂, B₂, hA₂, hB₂, pA₂, pB₂, ba₂, ab₂⟩ =>
    .of_raw (fun x => A₂ x * A₁ x) (fun x => B₁ x * B₂ x)
      (cMatMul hA₂ hA₁) (cMatMul hB₁ hB₂)
      (fun x => by rw [← Matrix.mul_assoc, idem_left_absorb (G.idem x) (pA₂ x)])
      (fun x => by rw [Matrix.mul_assoc, idem_right_absorb (E.idem x) (pA₁ x)])
      (fun x => by rw [← Matrix.mul_assoc, idem_left_absorb (E.idem x) (pB₁ x)])
      (fun x => by rw [Matrix.mul_assoc, idem_right_absorb (G.idem x) (pB₂ x)])
      (fun x => by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B₂ x), ba₂ x, ← Matrix.mul_assoc,
        idem_right_absorb (F.idem x) (pB₁ x), ba₁ x])
      (fun x => by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A₁ x), ab₁ x, ← Matrix.mul_assoc,
        idem_right_absorb (F.idem x) (pA₂ x), ab₂ x])
private lemma KIso.of_perm {E F : KBundle X} (e : Fin E.n ≃ Fin F.n) (hP : ∀ x i j, F.P x i j
    = E.P x (e.symm i) (e.symm j)) : KIso E F :=
  have he (x i j) : ∑ k, E.P x i k * E.P x k j = E.P x i j := congr_fun (congr_fun (E.idem x) i) j
  have hs (x i j) := (e.symm.sum_comp fun k => E.P x i k * E.P x k j).trans (he x i j)
  .of_raw (fun x i j => E.P x (e.symm i) j) (fun x i j => E.P x i (e.symm j))
    (by have := E.cont; fun_prop) (by have := E.cont; fun_prop)
    (fun x => ext fun i j => by change ∑ k, F.P x i k * _ = _; simp_rw [hP]; exact hs x _ j)
    (fun x => ext fun i j => he x _ j) (fun x => ext fun i j => he x i _)
    (fun x => ext fun i j => by change ∑ k, _ * F.P x k j = _; simp_rw [hP]; exact hs x i _)
    (fun x => ext fun i j => hs x i j) (fun x => ext fun i j => (he x _ _).trans (hP x i j).symm)
private abbrev KBundle.triv (X : Type) [TopologicalSpace X] (r : ℕ) : KBundle X := ⟨r, fun _
    => 1, continuous_const, fun _ => mul_one 1⟩
private abbrev KBundle.compl (E : KBundle X) : KBundle X :=
  ⟨E.n, fun x => 1 - E.P x, continuous_const.sub E.cont,
    fun x => by simp [sub_mul, mul_sub, E.idem]⟩
private abbrev KBundle.dsum (E F : KBundle X) : KBundle X :=
  ⟨E.n + F.n, fun x => mDsum (E.P x) (F.P x), cont_rectDsum E.cont F.cont,
    fun x => by rw [matDsum_mul, E.idem, F.idem]⟩
private abbrev KBundle.tmul (E F : KBundle X) : KBundle X :=
  ⟨E.n * F.n, fun x => matRectKron (E.P x) (F.P x),
    by have := E.cont; have := F.cont; unfold matRectKron; fun_prop,
    fun x => by rw [matRectKron_mul, E.idem, F.idem]⟩
private abbrev KBundle.pullback (f : C(Y, X)) (E : KBundle X) : KBundle Y :=
  ⟨E.n, fun y => E.P (f y), E.cont.comp f.2, fun y => E.idem (f y)⟩
private lemma KIso.dsum {E₁ E₂ F₁ F₂ : KBundle X} : KIso E₁ E₂ → KIso F₁ F₂ → KIso
    (E₁.dsum F₁) (E₂.dsum F₂)
  | ⟨A₁, B₁, hA₁, hB₁, pA₁, pB₁, ba₁, ab₁⟩, ⟨A₂, B₂, hA₂, hB₂, pA₂, pB₂, ba₂, ab₂⟩ =>
    ⟨fun x => mRectSum (A₁ x) (A₂ x), fun x => mRectSum (B₁ x) (B₂ x), cont_rectDsum
      hA₁ hA₂, cont_rectDsum hB₁ hB₂,
      fun x => by dsimp only [KBundle.dsum]; rw [matRectDsum_mul, matRectDsum_mul, ← pA₁, ← pA₂],
      fun x => by dsimp only [KBundle.dsum]; rw [matRectDsum_mul, matRectDsum_mul, ← pB₁, ← pB₂],
      fun x => by simp [matRectDsum_mul, ba₁, ba₂], fun x => by simp [matRectDsum_mul, ab₁, ab₂]⟩
private lemma KIso.tmul {E₁ E₂ F₁ F₂ : KBundle X} : KIso E₁ E₂ → KIso F₁ F₂ → KIso
    (E₁.tmul F₁) (E₂.tmul F₂)
  | ⟨A₁, B₁, hA₁, hB₁, pA₁, pB₁, ba₁, ab₁⟩, ⟨A₂, B₂, hA₂, hB₂, pA₂, pB₂, ba₂, ab₂⟩ =>
    ⟨fun x => matRectKron (A₁ x) (A₂ x), fun x => matRectKron (B₁ x) (B₂ x),
      by unfold matRectKron; fun_prop, by unfold matRectKron; fun_prop,
      fun x => by dsimp only [KBundle.tmul]; rw [matRectKron_mul, matRectKron_mul, ← pA₁, ← pA₂],
      fun x => by dsimp only [KBundle.tmul]; rw [matRectKron_mul, matRectKron_mul, ← pB₁, ← pB₂],
      fun x => by simp [matRectKron_mul, ba₁, ba₂], fun x => by simp [matRectKron_mul, ab₁, ab₂]⟩
private lemma KIso.pullback (f : C(Y, X)) {E F : KBundle X} : KIso E F → KIso
    (E.pullback f) (F.pullback f)
  | ⟨A, B, hA, hB, h1, h2, h3, h4⟩ =>
    ⟨A ∘ f, B ∘ f, hA.comp f.2, hB.comp f.2, (h1 <| f ·), (h2 <| f ·), (h3 <| f ·), (h4 <| f ·)⟩
private lemma idemIso_dsum_comm (E F : KBundle X) : KIso (E.dsum F) (F.dsum E) :=
  .of_perm (finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)) fun _ i j => by
    obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective i <;>
      obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective j <;> simp [KBundle.dsum, mRectSum]
private lemma idemIso_dsum_assoc (E F G : KBundle X) : KIso ((E.dsum F).dsum G) (E.dsum
    (F.dsum G)) := by
  let e1 := finSumFinEquiv.symm.trans (Equiv.sumCongr (finSumFinEquiv (m := E.n) (n := F.n)).symm
    (.refl (Fin G.n)))
  let e2 := finSumFinEquiv.symm.trans (Equiv.sumCongr (.refl (Fin E.n))
    (finSumFinEquiv (m := F.n) (n := G.n)).symm)
  refine .of_perm (e1.trans ((Equiv.sumAssoc _ _ _).trans e2.symm)) fun _ i j => ?_
  obtain ⟨_ | _ | _, rfl⟩ := e2.symm.surjective i <;>
    obtain ⟨_ | _ | _, rfl⟩ := e2.symm.surjective j <;> simp [KBundle.dsum, e1, e2, mRectSum]
private lemma idemIso_dsum_zero (E : KBundle X) : KIso (E.dsum (.triv X 0)) E :=
  .of_perm (finCongr (Nat.add_zero E.n)) fun _ i j => by
    have h (k : Fin E.n) : finSumFinEquiv.symm (Fin.cast (Nat.add_zero E.n).symm k) = .inl k :=
      finSumFinEquiv.symm_apply_eq.mpr rfl
    exact (congr_arg₂ (fromBlocks (E.P _) 0 0 1) (h i) (h j)).symm
private lemma idemIso_triv_add (X : Type) [TopologicalSpace X] (r s : ℕ) : KIso ((KBundle.triv
    X r).dsum (.triv X s)) (.triv X (r + s)) :=
  .of_perm (.refl _) fun _ i j => congr_fun (congr_fun (matDsum_one r s).symm i) j
private lemma idemIso_dsum_compl (E : KBundle X) : KIso (E.dsum E.compl) (.triv X E.n) := by
  have he := E.idem; have hc : ∀ x, (1 - E.P x) * (1 - E.P x) = 1 - E.P x := E.compl.idem
  have hEc := E.cont
  exact .of_raw (fun x => rowJoin (E.P x) (1 - E.P x)) (fun x => colJoin (E.P x) (1 - E.P x))
    (continuous_matrix fun _ j => by dsimp [rowJoin]; cases finSumFinEquiv.symm j <;> fun_prop)
    (continuous_matrix fun i _ => by dsimp [colJoin]; cases finSumFinEquiv.symm i <;> fun_prop)
    (fun _ => Matrix.one_mul _)
    (fun x => ext fun i j => by
      obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective j
      · simpa [KBundle.dsum, mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, rowJoin,
          mRectSum] using congr_fun (congr_fun (he x) i) a
      · have h : finSumFinEquiv.symm (a.addNat E.n) = .inr a :=
          finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp))
        simpa [KBundle.dsum, mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, rowJoin,
          mRectSum, h] using congr_fun (congr_fun (hc x) i) a)
    (fun x => ext fun i j => by
      obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective i
      · simpa [KBundle.dsum, mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, colJoin,
          mRectSum] using congr_fun (congr_fun (he x) a) j
      · have h : finSumFinEquiv.symm (a.addNat E.n) = .inr a :=
          finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp))
        simpa [KBundle.dsum, mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, colJoin,
          mRectSum, h] using congr_fun (congr_fun (hc x) a) j)
    (fun _ => Matrix.mul_one _)
    (fun x => by simp [colJoin_mul_rowJoin, KBundle.dsum, mRectSum, mul_sub, sub_mul, he x])
    (fun x => by simp [rowJoin_mul_colJoin, he x, hc x])
private lemma idemIso_tmul_comm (E F : KBundle X) : KIso (E.tmul F) (F.tmul E) :=
  .of_perm (finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)) fun _ i j => by
    obtain ⟨_, rfl⟩ := finProdFinEquiv.surjective i; obtain ⟨_, rfl⟩ := finProdFinEquiv.surjective j
    simp [KBundle.tmul, matRectKron, mul_comm]
private lemma idemIso_tmul_assoc (E F G : KBundle X) : KIso ((E.tmul F).tmul G) (E.tmul
    (F.tmul G)) := by
  let e1 := finProdFinEquiv.symm.trans (Equiv.prodCongr (finProdFinEquiv (m := E.n) (n := F.n)).symm
    (.refl (Fin G.n)))
  let e2 := finProdFinEquiv.symm.trans (Equiv.prodCongr (.refl (Fin E.n))
    (finProdFinEquiv (m := F.n) (n := G.n)).symm)
  refine .of_perm (e1.trans ((Equiv.prodAssoc _ _ _).trans e2.symm)) fun _ i j => ?_
  obtain ⟨⟨_, _, _⟩, rfl⟩ := e2.symm.surjective i; obtain ⟨⟨_, _, _⟩, rfl⟩ := e2.symm.surjective j
  simp [KBundle.tmul, e1, e2, matRectKron, _root_.mul_assoc]
private lemma idemIso_tmul_zero (E : KBundle X) : KIso (E.tmul (.triv X 0)) (.triv X 0) :=
  .of_perm (finCongr (Nat.mul_zero E.n)) fun _ i => i.elim0
private lemma idemIso_tmul_dsum (E F G : KBundle X) : KIso (E.tmul (F.dsum G)) ((E.tmul
    F).dsum (E.tmul G)) := by
  let e1 := finProdFinEquiv.symm.trans (Equiv.prodCongr (.refl (Fin E.n))
    (finSumFinEquiv (m := F.n) (n := G.n)).symm)
  let e2 := finSumFinEquiv.symm.trans (Equiv.sumCongr (finProdFinEquiv (m := E.n) (n := F.n)).symm
    (finProdFinEquiv (m := E.n) (n := G.n)).symm)
  refine .of_perm (e1.trans ((Equiv.prodSumDistrib _ _ _).trans e2.symm)) fun _ i j => ?_
  obtain ⟨⟨_, _⟩ | ⟨_, _⟩, rfl⟩ := e2.symm.surjective i <;>
    obtain ⟨⟨_, _⟩ | ⟨_, _⟩, rfl⟩ := e2.symm.surjective j <;>
    simp [KBundle.dsum, KBundle.tmul, e1, e2, mRectSum, matRectKron]
private lemma kIso_close {E F : KBundle X} (hn : E.n = F.n) (hc : ∀ x, matL1 (E.P x - (F.P
    x).submatrix (Fin.cast hn) (Fin.cast hn)) ≤ 1 / 2) : KIso E F := by
  rcases E with ⟨n, P, hP, iP⟩; rcases F with ⟨_, Q, hQ, iQ⟩; cases hn
  let D (x : X) := (P x - Q x) ^ 2
  have hD (x) : matL1 (D x) ≤ 1 / 4 := by
    have h0 : matL1 (P x - Q x) ≤ 1 / 2 := by simpa using hc x
    simpa [D, sq] using (matL1_mul_le _ _).trans (by nlinarith [matL1_nonneg (P x - Q x)])
  have h1 (x) : matL1 (D x) < 1 := (hD x).trans_lt (by norm_num)
  have hsc {R S : SqMat n} (hR : R * R = R) (hS : S * S = S) :
      R * (1 - (R - S) ^ 2) = R * S * R ∧ R * (R - S) ^ 2 = (R - S) ^ 2 * R := by
    have hd : (R - S) ^ 2 = R - R * S - S * R + S := by simp [sq, sub_mul, mul_sub, hR, hS]; abel
    exact ⟨by simp only [hd, mul_sub, mul_add, mul_one, ← mul_assoc, hR]; abel,
      by simp only [hd, mul_sub, mul_add, sub_mul, add_mul, ← mul_assoc, hR]
         simp only [mul_assoc, hR]; abel⟩
  have hds (x) : (Q x - P x) ^ 2 = D x := by simp [D, sq, sub_mul, mul_sub]; abel
  have hQc (x) : Q x * D x = D x * Q x := hds x ▸ (hsc (iQ x) (iP x)).2
  exact .of_raw (fun x => Q x * P x) (fun x => P x * Q x * matNeumann (D x))
    (cMatMul hQ hP) (cMatMul (cMatMul hP hQ)
      (by have hDc : Continuous D := by
            simp only [D, sq]
            exact cMatMul (by fun_prop : Continuous fun x => P x - Q x) (by fun_prop)
          exact continuous_iff_continuousAt.mpr fun x => (NormedRing.inverse_continuousAt
            (isUnit_one_sub_of_lt (h1 x)).unit).comp (f := fun y => 1 - D y)
            (continuous_const.sub hDc).continuousAt))
    (fun x => by rw [← mul_assoc, iQ x]) (fun x => by rw [mul_assoc, iP x])
    (fun x => by simp [← mul_assoc, iP x])
    (fun x => by rw [mul_assoc, ← matNeumann_comm (h1 x) (hQc x), ← mul_assoc, mul_assoc (P x), iQ])
    (fun x => by rw [mul_assoc, ← mul_assoc (matNeumann _), ← matNeumann_comm (h1 x) (hQc x), ←
      mul_assoc, ← mul_assoc, mul_assoc (P x) (Q x) (Q x), iQ x, mul_assoc (P x * Q x), ←
      matNeumann_comm (h1 x) (hsc (iP x) (iQ x)).2, ← mul_assoc, ← (hsc (iP x) (iQ x)).1, mul_assoc,
      matNeumann_one_sub_mul (h1 x), mul_one])
    (fun x => by rw [← mul_assoc, ← mul_assoc, mul_assoc (Q x) (P x) (P x), iP x, show Q x * P x * Q
      x = Q x * (1 - D x) from (hds x ▸ (hsc (iQ x) (iP x)).1).symm, mul_assoc,
      matNeumann_one_sub_mul (h1 x), mul_one])
private def sliceMap (X : Type) [TopologicalSpace X] (t : I) : C(X, X × I) :=
  ⟨fun x => (x, t), by fun_prop⟩
private lemma kIso_of_hom [CompactSpace X] (E : KBundle (X × I)) : KIso (E.pullback
    (sliceMap X 0)) (E.pullback (sliceMap X 1)) := by
  rcases isEmpty_or_nonempty X with hX | ⟨x₀⟩
  · exact ⟨hX.elim, hX.elim, continuous_of_discreteTopology, continuous_of_discreteTopology,
      hX.elim, hX.elim, hX.elim, hX.elim⟩
  have hst (t : I) : ∃ δ > 0, ∀ x s, dist s t < δ → matL1 (E.P (x, t) - E.P (x, s)) ≤ 1 / 2 := by
    have ho : IsOpen {p : X × I | matL1 (E.P (p.1, t) - E.P p) < 1 / 2} := isOpen_lt
      (continuous_matL1.comp ((E.cont.comp (by fun_prop)).sub E.cont)) continuous_const
    choose U V hU hV hx ht hUV using fun x => isOpen_prod_iff.mp ho x t (by simp [matL1])
    choose r hr hrV using fun x => Metric.isOpen_iff.mp (hV x) t (ht x)
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U hU fun x _ => mem_iUnion.mpr ⟨x, hx x⟩
    by_cases hX : Nonempty X; swap; · exact ⟨1, one_pos, fun x => (hX ⟨x⟩).elim⟩
    obtain ⟨y₀, hy₀, _⟩ := mem_iUnion₂.mp (hS (mem_univ hX.some))
    refine ⟨S.inf' ⟨y₀, hy₀⟩ r, (lt_inf'_iff _).mpr fun x _ => hr x, fun x s hs => ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hS (mem_univ x))
    exact (hUV y (mk_mem_prod hxy (hrV y (mem_ball.mpr (hs.trans_le (inf'_le r hy)))))).le
  choose δ hδ hle using hst
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun t => ball t (δ t / 2))
    (fun _ => isOpen_ball) fun t _ => mem_iUnion.mpr ⟨t, mem_ball_self (half_pos (hδ t))⟩
  obtain ⟨t₀, ht₀, _⟩ := mem_iUnion₂.mp (hT (mem_univ 0))
  set η := T.inf' ⟨t₀, ht₀⟩ fun t => δ t / 2
  have hη : 0 < η := (lt_inf'_iff _).mpr fun t _ => half_pos (hδ t)
  obtain ⟨N, hN⟩ := exists_nat_gt η⁻¹; have hNp : (0 : ℝ) < N := (inv_pos.mpr hη).trans hN
  let pt (k : ℕ) : I := ⟨min (k / N) 1, by positivity, min_le_right _ _⟩
  have hch (k : ℕ) (hk : k ≤ N) :
      KIso (E.pullback (sliceMap X 0)) (E.pullback (sliceMap X (pt k))) := by
    induction k with
    | zero => simpa [show pt 0 = 0 from Subtype.ext (by simp [pt])] using KIso.refl _
    | succ k ih =>
      obtain ⟨t, ht, hkt⟩ := mem_iUnion₂.mp (hT (mem_univ (pt k)))
      have hd : dist (pt (k + 1)) (pt k) < η := by
        change |min (((k + 1 : ℕ) : ℝ) / N) 1 - min ((k : ℝ) / N) 1| < η
        rw [min_eq_left ((div_le_one hNp).mpr (by exact_mod_cast hk)),
          min_eq_left ((div_le_one hNp).mpr (by exact_mod_cast k.le_succ.trans hk)), Nat.cast_succ,
          add_div, add_sub_cancel_left, abs_of_pos (one_div_pos.mpr hNp), one_div]
        exact inv_lt_of_inv_lt₀ hη hN
      have h1 := mem_ball.mp hkt; have h2 := inf'_le (fun s => δ s / 2) ht
      exact (ih (by omega)).trans ((kIso_close (E := E.pullback (sliceMap X t))
        (F := E.pullback (sliceMap X (pt k))) rfl fun x => hle t x _ (by linarith [hδ t])
        ).symm.trans (kIso_close rfl fun x =>
          hle t x _ ((dist_triangle _ (pt k) t).trans_lt (by linarith [hδ t]))))
  simpa [show pt N = 1 from Subtype.ext (by simp [pt, div_self hNp.ne'])] using hch N le_rfl
private def MapsHomotopic (f g : C(X, Y)) : Prop :=
  ∃ H : C(X × I, Y), (∀ x, H (x, 0) = f x) ∧ (∀ x, H (x, 1) = g x)
private lemma idemIso_pullback_of_homotopic [CompactSpace X] {f g : C(X, Y)} (h : MapsHomotopic f g)
    (E : KBundle Y) : KIso (E.pullback f) (E.pullback g) := by
  rcases h with ⟨H, h0, h1⟩; have hi := kIso_of_hom (E.pullback H)
  rwa [show (E.pullback H).pullback (sliceMap X 0) = E.pullback f by cases E; simp [sliceMap, h0],
    show (E.pullback H).pullback (sliceMap X 1) = E.pullback g by cases E; simp [sliceMap, h1]]
    at hi
private lemma dsum_perm4 (A B C D : KBundle X) : KIso ((A.dsum B).dsum (C.dsum D)) ((A.dsum
    C).dsum (B.dsum D)) :=
  (idemIso_dsum_assoc A B _).trans (((KIso.refl A).dsum ((idemIso_dsum_assoc B C D).symm.trans
    (((idemIso_dsum_comm B C).dsum (.refl D)).trans (idemIso_dsum_assoc C B D)))).trans
    (idemIso_dsum_assoc A C _).symm)
private def kSetoid (X : Type) [TopologicalSpace X] : Setoid (KBundle X × KBundle X) where
  r p q := ∃ G, KIso ((p.1.dsum q.2).dsum G) ((q.1.dsum p.2).dsum G)
  iseqv := ⟨fun _ => ⟨.triv X 0, .refl _⟩, fun ⟨G, h⟩ => ⟨G, h.symm⟩, by
    rintro ⟨E₁, F₁⟩ ⟨E₂, F₂⟩ ⟨E₃, F₃⟩ ⟨G₁, h₁⟩ ⟨G₂, h₂⟩
    have sw (A B C D : KBundle X) := ((KIso.refl _).dsum (idemIso_dsum_comm C D)).trans
      ((dsum_perm4 A B D C).trans ((KIso.refl _).dsum (idemIso_dsum_comm B C)))
    exact ⟨(E₂.dsum F₂).dsum (G₁.dsum G₂), (idemIso_dsum_assoc _ _ _).symm.trans (((sw E₁ F₃ E₂
      F₂).dsum (.refl _)).trans ((dsum_perm4 _ _ G₁ G₂).trans ((h₁.dsum h₂).trans ((dsum_perm4 _ _
      G₁ G₂).symm.trans (((((idemIso_dsum_comm E₂ F₁).dsum (idemIso_dsum_comm E₃ F₂)).trans ((sw F₁
      E₃ F₂ E₂).symm.trans ((idemIso_dsum_comm F₁ E₃).dsum (idemIso_dsum_comm F₂ E₂)))).dsum (.refl
      _)).trans (idemIso_dsum_assoc _ _ _))))))⟩⟩
private def KGrp (X : Type) [TopologicalSpace X] : Type := Quotient (kSetoid X)
private def kMk (E F : KBundle X) : KGrp X := Quotient.mk (kSetoid X) (E, F)
private def kOf (E : KBundle X) : KGrp X := kMk E (.triv X 0)
private lemma kMk_eq_of_iso {E₁ E₂ F₁ F₂ : KBundle X} (hE : KIso E₁ E₂) (hF : KIso F₁ F₂) :
    kMk E₁ F₁ = kMk E₂ F₂ := sound ⟨.triv X 0, (hE.dsum hF.symm).dsum (.refl _)⟩
private lemma kOf_iso {E F : KBundle X} (h : KIso E F) : kOf E = kOf F :=
  kMk_eq_of_iso h (.refl _)
private lemma kOf_conj_iso {E F : KBundle X} (hn : E.n = F.n) (U V : X → SqMat E.n) (hU :
    Continuous U) (hV : Continuous V) (hVU : ∀ x, V x * U x = 1) (hF : ∀ x, (F.P x).submatrix
    (Fin.cast hn) (Fin.cast hn) = U x * E.P x * V x) : kOf E = kOf F := by
  rcases E with ⟨n, P, cP, iP⟩; rcases F with ⟨_, Q, _, _⟩; cases hn
  have hF' (x) : Q x = U x * P x * V x := hF x
  exact kOf_iso <| .of_raw (fun x => U x * P x) (fun x => P x * V x)
    (cMatMul hU cP) (cMatMul cP hV)
    (fun x => by dsimp; rw [hF', mul_assoc, ← mul_assoc (V x), hVU, one_mul, mul_assoc, iP])
    (fun x => by dsimp; rw [mul_assoc, iP]) (fun x => by dsimp; rw [← mul_assoc, iP])
    (fun x => by dsimp; rw [hF', ← mul_assoc, ← mul_assoc, mul_assoc (P x) (V x), hVU, mul_one, iP])
    (fun x => by dsimp; rw [mul_assoc, ← mul_assoc (V x), hVU, one_mul, iP])
    (fun x => by dsimp; rw [hF', mul_assoc, ← mul_assoc (P x), iP, ← mul_assoc])
private def kAdd : KGrp X → KGrp X → KGrp X :=
  Quotient.lift₂ (fun p q => kMk (p.1.dsum q.1) (p.2.dsum q.2)) fun _ _ _ _ ⟨G₁, h₁⟩ ⟨G₂, h₂⟩ =>
    sound ⟨G₁.dsum G₂, ((dsum_perm4 _ _ _ _).dsum (.refl _)).trans ((dsum_perm4 _ _ G₁
      G₂).trans ((h₁.dsum h₂).trans ((dsum_perm4 _ _ G₁ G₂).symm.trans ((dsum_perm4 _ _ _
      _).symm.dsum (.refl _)))))⟩
private def kNeg : KGrp X → KGrp X :=
  Quotient.lift (fun p => kMk p.2 p.1) fun p q ⟨G, h⟩ => sound ⟨G, ((idemIso_dsum_comm p.2
    q.1).dsum (.refl G)).trans
      (h.symm.trans ((idemIso_dsum_comm p.1 q.2).dsum (.refl G)))⟩
private def kMul : KGrp X → KGrp X → KGrp X :=
  have step {E₁ F₁ E₂ F₂ : KBundle X} (C D) : (kSetoid X).r (E₁, F₁) (E₂, F₂) →
      (kSetoid X).r ((E₁.tmul C).dsum (F₁.tmul D), (E₁.tmul D).dsum (F₁.tmul C))
        ((E₂.tmul C).dsum (F₂.tmul D), (E₂.tmul D).dsum (F₂.tmul C)) := fun ⟨G, hG⟩ => by
    have dR (A B W : KBundle X) := ((idemIso_tmul_comm A W).dsum (idemIso_tmul_comm B W)).trans
      ((idemIso_tmul_dsum W A B).symm.trans (idemIso_tmul_comm W _))
    have sd (A B U V : KBundle X) :=
      ((((KIso.refl _).dsum (idemIso_dsum_comm _ _)).trans ((dsum_perm4 _ _ _ _).trans
        ((KIso.refl _).dsum (idemIso_dsum_comm _ _)))).dsum (.refl _)).trans ((dsum_perm4 _ _ _
        _).trans ((((dR A V C).dsum (.refl _)).trans (dR _ G C)).dsum (((dR U B D).dsum (.refl
        _)).trans (dR _ G D))))
    exact ⟨_, (sd E₁ F₁ E₂ F₂).trans (((hG.tmul (.refl C)).dsum (hG.symm.tmul (.refl D))).trans (sd
      E₂ F₂ E₁ F₁).symm)⟩
  have sym (p q : KBundle X × KBundle X) :
      kMk ((p.1.tmul q.1).dsum (p.2.tmul q.2)) ((p.1.tmul q.2).dsum (p.2.tmul q.1)) =
      kMk ((q.1.tmul p.1).dsum (q.2.tmul p.2)) ((q.1.tmul p.2).dsum (q.2.tmul p.1)) :=
    kMk_eq_of_iso ((idemIso_tmul_comm p.1 q.1).dsum (idemIso_tmul_comm p.2 q.2))
      (((idemIso_tmul_comm p.1 q.2).dsum (idemIso_tmul_comm p.2 q.1)).trans (idemIso_dsum_comm _ _))
  Quotient.lift₂ (fun p q => kMk ((p.1.tmul q.1).dsum (p.2.tmul q.2))
      ((p.1.tmul q.2).dsum (p.2.tmul q.1)))
    fun p₁ q₁ p₂ q₂ hp hq => (sound (step q₁.1 q₁.2 hp)).trans
      ((sym p₂ q₁).trans ((sound (step p₂.1 p₂.2 hq)).trans (sym q₂ p₂)))
private instance : CommRing (KGrp X) := by
  have zL (E : KBundle X) := (idemIso_tmul_comm (.triv X 0) E).trans (idemIso_tmul_zero E)
  have oL (E : KBundle X) : KIso ((KBundle.triv X 1).tmul E) E :=
    .of_perm (finCongr (Nat.one_mul E.n)) fun _ _ _ => by
      have h (k : Fin E.n) : (finProdFinEquiv (m := 1) (n := E.n)).symm
          ((finCongr (Nat.one_mul E.n)).symm k) = (0, k) :=
        finProdFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp [finProdFinEquiv]))
      simp only [KBundle.tmul, matRectKron, h, one_apply, ↓reduceIte, one_mul]
  have mc (u v : KGrp X) : kMul u v = kMul v u := inductionOn₂ u v fun a b =>
    kMk_eq_of_iso ((idemIso_tmul_comm a.1 b.1).dsum (idemIso_tmul_comm a.2 b.2))
      (((idemIso_tmul_comm a.1 b.2).dsum (idemIso_tmul_comm a.2 b.1)).trans (idemIso_dsum_comm _ _))
  have ld (u v w : KGrp X) : kMul u (kAdd v w) = kAdd (kMul u v) (kMul u w) :=
    Quotient.inductionOn₃ u v w fun a b c => kMk_eq_of_iso
      (((idemIso_tmul_dsum a.1 b.1 c.1).dsum (idemIso_tmul_dsum a.2 b.2 c.2)).trans (dsum_perm4 _ _
        _ _))
      (((idemIso_tmul_dsum a.1 b.2 c.2).dsum (idemIso_tmul_dsum a.2 b.1 c.1)).trans (dsum_perm4 _ _
        _ _))
  have rd (u v w : KGrp X) : kMul (kAdd u v) w = kAdd (kMul u w) (kMul v w) := by
    simp [mc _ w, ld]
  have hm (E F : KBundle X) : kMul (kOf E) (kOf F) = kOf (E.tmul F) :=
    kMk_eq_of_iso (((KIso.refl _).dsum (zL _)).trans (idemIso_dsum_zero _)) (((idemIso_tmul_zero
      E).dsum (zL F)).trans (idemIso_dsum_zero _))
  have zm (a : KGrp X) : kMul (kOf (.triv X 0)) a = kOf (.triv X 0) :=
    inductionOn a fun a =>
      kMk_eq_of_iso (((zL a.1).dsum (zL a.2)).trans (idemIso_dsum_zero _)) (((zL a.2).dsum (zL
        a.1)).trans (idemIso_dsum_zero _))
  have om (a : KGrp X) : kMul (kOf (.triv X 1)) a = a := inductionOn a fun a =>
    kMk_eq_of_iso (((oL a.1).dsum (zL a.2)).trans (idemIso_dsum_zero a.1)) (((oL a.2).dsum (zL
      a.1)).trans (idemIso_dsum_zero a.2))
  have ac (a b : KGrp X) : kAdd a b = kAdd b a := inductionOn₂ a b fun a b =>
    kMk_eq_of_iso (idemIso_dsum_comm a.1 b.1) (idemIso_dsum_comm a.2 b.2)
  have az (a : KGrp X) : kAdd a (kOf (.triv X 0)) = a := inductionOn a fun a =>
    kMk_eq_of_iso (idemIso_dsum_zero a.1) (idemIso_dsum_zero a.2)
  exact
    { add := kAdd, zero := kOf (.triv X 0), neg := kNeg, mul := kMul, one := kOf (.triv X 1)
      add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun a b c =>
        kMk_eq_of_iso (idemIso_dsum_assoc a.1 b.1 c.1) (idemIso_dsum_assoc a.2 b.2 c.2)
      add_zero := az, zero_add := fun a => (ac _ a).trans (az a), add_comm := ac
      neg_add_cancel := fun a => inductionOn a fun a => sound ⟨.triv X 0,
        ((idemIso_dsum_zero _).trans ((idemIso_dsum_comm a.2 a.1).trans
          ((idemIso_dsum_zero _).symm.trans (idemIso_dsum_comm _ _)))).dsum (.refl _)⟩
      nsmul := @nsmulRec _ ⟨kOf (.triv X 0)⟩ ⟨kAdd⟩
      zsmul := @zsmulRec _ ⟨kOf (.triv X 0)⟩ ⟨kAdd⟩ ⟨kNeg⟩ (@nsmulRec _ ⟨kOf (.triv X 0)⟩ ⟨kAdd⟩)
      mul_comm := mc, left_distrib := ld, right_distrib := rd
      zero_mul := zm, mul_zero := fun a => (mc a _).trans (zm a)
      one_mul := om, mul_one := fun a => (mc a _).trans (om a)
      mul_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
        have hmk (E F : KBundle X) : kMk E F = kAdd (kOf E) (kNeg (kOf F)) :=
          kMk_eq_of_iso (idemIso_dsum_zero E).symm ((idemIso_dsum_comm _ F).trans (idemIso_dsum_zero
            F)).symm
        have nL (u v : KGrp X) : kMul (kNeg u) v = kNeg (kMul u v) :=
          inductionOn₂ u v fun _ _ =>
            kMk_eq_of_iso (idemIso_dsum_comm _ _) (idemIso_dsum_comm _ _)
        have nR (u v : KGrp X) : kMul u (kNeg v) = kNeg (kMul u v) :=
          inductionOn₂ u v fun _ _ => rfl
        have nn (u : KGrp X) : kNeg (kNeg u) = u := inductionOn u fun _ => rfl
        change kMul (kMul (kMk a.1 a.2) (kMk b.1 b.2)) (kMk c.1 c.2) = kMul (kMk a.1 a.2) (kMul (kMk
          b.1 b.2) (kMk c.1 c.2))
        simp only [hmk, ld, rd, nL, nR, nn, hm, fun E F G : KBundle X => kOf_iso
          (idemIso_tmul_assoc E F G)] }
private lemma kMk_eq_sub (E F : KBundle X) : kMk E F = kOf E - kOf F :=
  (kMk_eq_of_iso (idemIso_dsum_zero E) ((idemIso_dsum_comm _ F).trans (idemIso_dsum_zero F))).symm
private lemma kOf_dsum (E F : KBundle X) : kOf (E.dsum F) = kOf E + kOf F :=
  (kMk_eq_of_iso (.refl _) (idemIso_dsum_zero _)).symm
private lemma kOf_tmul (E F : KBundle X) : kOf (E.tmul F) = kOf E * kOf F :=
  have zL (U : KBundle X) := (idemIso_tmul_comm (.triv X 0) U).trans (idemIso_tmul_zero U)
  (kMk_eq_of_iso (((KIso.refl _).dsum (zL _)).trans (idemIso_dsum_zero _)) (((idemIso_tmul_zero
    E).dsum (zL F)).trans (idemIso_dsum_zero _))).symm
private lemma kOf_triv_one (X : Type) [TopologicalSpace X] : kOf (.triv X 1) = (1 : KGrp X) := rfl
private lemma kOf_zero_bundle {E : KBundle X} (h : ∀ x, E.P x = 0) : kOf E = 0 :=
  kOf_iso (F := .triv X 0) ⟨0, 0, continuous_const, continuous_const, fun _ => by simp,
    fun _ => by simp, fun x => by simp [h x], fun _ => ext fun i => i.elim0⟩
private lemma kOf_triv_add (X : Type) [TopologicalSpace X] (a b : ℕ) : kOf (.triv X a) + kOf (.triv
    X b) = kOf (.triv X (a + b)) :=
  (kOf_dsum _ _).symm.trans (kOf_iso (idemIso_triv_add X a b))
private lemma kOf_triv_natCast (X : Type) [TopologicalSpace X] : ∀ r : ℕ, kOf (.triv X r) = (r :
    KGrp X)
  | 0 => Nat.cast_zero.symm
  | r + 1 => by rw [← kOf_triv_add, kOf_triv_natCast X r, kOf_triv_one, Nat.cast_succ]
private lemma kOf_compl (E : KBundle X) : kOf E + kOf E.compl = kOf (.triv X E.n) :=
  (kOf_dsum _ _).symm.trans (kOf_iso (idemIso_dsum_compl E))
private lemma kGroup_eq_kOf_sub_triv (x : KGrp X) : ∃ (E : KBundle X) (r : ℕ), x = kOf E - kOf
    (.triv X r) :=
  inductionOn x fun p => ⟨p.1.dsum p.2.compl, p.2.n, by
    change kMk p.1 p.2 = _; rw [kMk_eq_sub, kOf_dsum, ← kOf_compl p.2]; ring⟩
private lemma kOf_eq_iff {E F : KBundle X} : kOf E = kOf F ↔ ∃ k, KIso (E.dsum (.triv X k))
    (F.dsum (.triv X k)) := Quotient.eq.trans ⟨fun ⟨G, h⟩ => ⟨G.n, ((idemIso_dsum_zero E).symm.dsum
      (idemIso_dsum_compl G).symm).trans ((idemIso_dsum_assoc _ G G.compl).symm.trans
      ((h.dsum (.refl _)).trans ((idemIso_dsum_assoc _ G G.compl).trans
        ((idemIso_dsum_zero F).dsum (idemIso_dsum_compl G)))))⟩,
    fun ⟨k, h⟩ => ⟨.triv X k, ((idemIso_dsum_zero E).dsum (.refl _)).trans
      (h.trans ((idemIso_dsum_zero F).symm.dsum (.refl _)))⟩⟩
private def kMap (f : C(Y, X)) : KGrp X →+* KGrp Y where
  toFun := Quotient.lift (fun p => kMk (p.1.pullback f) (p.2.pullback f))
    fun _ _ ⟨G, h⟩ => sound ⟨G.pullback f, h.pullback f⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' x y := inductionOn₂ x y fun _ _ => rfl
  map_add' x y := inductionOn₂ x y fun _ _ => rfl
private lemma kMap_kOf (f : C(Y, X)) (E : KBundle X) : kMap f (kOf E) = kOf (E.pullback f) := rfl
private lemma kMap_id (X : Type) [TopologicalSpace X] (x : KGrp X) : kMap (.id X) x = x :=
  inductionOn x fun _ => rfl
private lemma kMap_comp (f : C(Y, X)) (g : C(Z, Y)) (x : KGrp X) : kMap g (kMap f x) = kMap
    (f.comp g) x := inductionOn x fun _ => rfl
private lemma kMap_of_hom [CompactSpace Y] {f g : C(Y, X)} (h : MapsHomotopic f g) (x :
    KGrp X) : kMap f x = kMap g x := inductionOn x fun p =>
  kMk_eq_of_iso (idemIso_pullback_of_homotopic h p.1) (idemIso_pullback_of_homotopic h p.2)
private lemma kMap_homeo_zero (e : X ≃ₜ Y) {u : KGrp Y} : kMap (toCM e) u = 0 ↔ u = 0
    :=
  ⟨fun h => by simpa [kMap_comp, show (toCM e).comp (toCM e.symm) = .id Y
      from ContinuousMap.ext e.apply_symm_apply, kMap_id] using congr_arg (kMap (toCM e.symm)) h,
        fun h => h ▸ map_zero _⟩
private def kUnitEquiv : KGrp Unit ≃+* ℤ := by
  have fac (E : KBundle Unit) : ∃ r : ℕ, trace (E.P ()) = r ∧ KIso E (.triv Unit r) := by
    let f := toLin' (E.P ()); let b := Module.finBasis ℂ (LinearMap.range f)
    let inc := (LinearMap.range f).subtype.comp b.equivFun.symm.toLinearMap
    let prj := b.equivFun.toLinearMap.comp f.rangeRestrict
    have hBA : inc.toMatrix' * prj.toMatrix' = E.P () := by
      rw [← LinearMap.toMatrix'_comp, show inc.comp prj = f by ext; simp [inc, prj],
        LinearMap.toMatrix'_toLin']
    have hAB : prj.toMatrix' * inc.toMatrix' = 1 := by
      rw [← LinearMap.toMatrix'_comp, show prj.comp inc = .id from LinearMap.ext fun v => by
        obtain ⟨u, hu⟩ := (b.equivFun.symm v).2
        refine (congr_arg b.equivFun (Subtype.ext ?_)).trans (b.equivFun.apply_symm_apply v)
        change E.P () *ᵥ (b.equivFun.symm v).1 = _; rw [← hu]
        exact (mulVec_mulVec u _ _).trans (congr_arg (· *ᵥ u) (E.idem ())), LinearMap.toMatrix'_id]
    exact ⟨Module.finrank ℂ (LinearMap.range f),
      by rw [← hBA, trace_mul_comm, hAB, trace_one, Fintype.card_fin],
      .of_raw (fun _ => prj.toMatrix') (fun _ => inc.toMatrix') continuous_const continuous_const
        (fun _ => Matrix.one_mul _)
        (fun ⟨⟩ => by dsimp; rw [← hBA]; simp [← Matrix.mul_assoc, hAB])
        (fun ⟨⟩ => by dsimp; rw [← hBA]; simp [Matrix.mul_assoc, hAB])
        (fun _ => Matrix.mul_one _)
        (fun ⟨⟩ => hBA) (fun _ => hAB)⟩
  choose rk hrk hiso using fac
  have hd (E F) : rk (E.dsum F) = rk E + rk F := Nat.cast_injective (R := ℂ) <| by
    simp only [Nat.cast_add, ← hrk, KBundle.dsum, trace, Matrix.diag_apply, mRectSum,
      reindex_apply, submatrix_apply, ← finSumFinEquiv.sum_comp, symm_apply_apply,
      Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂]
  have hm (E F) : rk (E.tmul F) = rk E * rk F := Nat.cast_injective (R := ℂ) <| by
    simp only [Nat.cast_mul, ← hrk, KBundle.tmul, trace, Matrix.diag_apply, matRectKron, ←
      finProdFinEquiv.sum_comp, symm_apply_apply, Fintype.sum_prod_type, sum_mul_sum]
  have ht (r) : rk (.triv Unit r) = r := Nat.cast_injective (R := ℂ) <| by
    simpa [KBundle.triv] using (hrk (.triv Unit r)).symm
  let hom : KGrp Unit →+* ℤ :=
    { toFun := Quotient.lift (fun p => (rk p.1 : ℤ) - rk p.2) fun p q ⟨G, _, _, _, _, _, _, ba,
        ab⟩ => by
        have : rk ((p.1.dsum q.2).dsum G) = rk ((q.1.dsum p.2).dsum G) :=
          Nat.cast_injective (R := ℂ) (by rw [← hrk, ← hrk, ← ba (), trace_mul_comm, ab ()])
        simp only [hd] at this; omega
      map_zero' := by change (rk (.triv Unit 0) : ℤ) - _ = 0; simp [ht]
      map_one' := by change (rk (.triv Unit 1) : ℤ) - _ = 1; simp [ht]
      map_add' := fun x y => inductionOn₂ x y fun p q => by
        change (rk (p.1.dsum q.1) : ℤ) - rk (p.2.dsum q.2) = (rk p.1 - rk p.2) + (rk q.1 - rk q.2)
        simp only [hd]; push_cast; ring
      map_mul' := fun x y => inductionOn₂ x y fun p q => by
        change (rk ((p.1.tmul q.1).dsum (p.2.tmul q.2)) : ℤ) - rk ((p.1.tmul q.2).dsum (p.2.tmul
          q.1)) = (rk p.1 - rk p.2) * (rk q.1 - rk q.2)
        simp only [hd, hm]; push_cast; ring }
  refine RingEquiv.ofBijective hom ⟨fun x y => inductionOn₂ x y fun p q h => ?_, fun z =>
    ⟨z, map_intCast hom z⟩⟩
  have he : rk p.1 + rk q.2 = rk q.1 + rk p.2 := by
    change (rk p.1 : ℤ) - rk p.2 = rk q.1 - rk q.2 at h; omega
  exact sound ⟨.triv Unit 0, ((((hiso p.1).dsum (hiso q.2)).trans (idemIso_triv_add ..)
    ).trans (he ▸ ((hiso q.1).dsum (hiso p.2)).trans (idemIso_triv_add ..)).symm).dsum (.refl _)⟩
private def kRank (x₀ : X) : KGrp X →+* ℤ := kUnitEquiv.toRingHom.comp (kMap (.const Unit x₀))
private def KRed (X : Type) [TopologicalSpace X] (x₀ : X) : Ideal (KGrp X) :=
  RingHom.ker (kRank x₀)
private lemma mem_kRed_iff (x₀ : X) (a : KGrp X) : a ∈ KRed X x₀ ↔ kRank x₀ a = 0 := Iff.rfl
private lemma kMap_kRed {x₀ : X} {y₀ : Y} (f : C(Y, X)) (hf : f y₀ = x₀) {a : KGrp X} (ha : a
    ∈ KRed X x₀) : kMap f a ∈ KRed Y y₀ := by
  change kUnitEquiv (kMap _ (kMap f a)) = 0
  rwa [kMap_comp, show f.comp (.const Unit y₀) = .const Unit x₀ from ContinuousMap.ext fun _ => hf]
private lemma kMap_const0 {x₀ : X} (f : C(Y, X)) (hf : ∀ y, f y = x₀) {u : KGrp X} (hu :
    u ∈ KRed X x₀) : kMap f u = 0 := by
  rw [show f = (ContinuousMap.const Unit x₀).comp (.const Y ()) from ContinuousMap.ext hf, ←
    kMap_comp, kUnitEquiv.injective (hu.trans (map_zero _).symm), map_zero]
private def cSetoid (X : Type) (A : Set X) : Setoid (X ⊕ Unit) where
  r u v := u = v ∨ (u ∈ Sum.inl '' A ∪ {.inr ()} ∧ v ∈ Sum.inl '' A ∪ {.inr ()})
  iseqv := ⟨fun _ => .inl rfl, fun h => h.imp Eq.symm And.symm, fun h₁ h₂ =>
    h₁.elim (· ▸ h₂) fun ⟨hu, hv⟩ => h₂.elim (· ▸ .inr ⟨hu, hv⟩) fun ⟨_, hw⟩ => .inr ⟨hu, hw⟩⟩
private def ColPt (X : Type) [TopologicalSpace X] (A : Set X) : Type :=
  Quotient (cSetoid X A)
private instance (A : Set X) : TopologicalSpace (ColPt X A) :=
  inferInstanceAs (TopologicalSpace (Quotient _))
private instance [CompactSpace X] (A : Set X) : CompactSpace (ColPt X A) :=
  Quotient.compactSpace
private def cBase (X : Type) [TopologicalSpace X] (A : Set X) : ColPt X A :=
  Quotient.mk (cSetoid X A) (.inr ())
private def cMap (X : Type) [TopologicalSpace X] (A : Set X) : C(X, ColPt X A) :=
  ⟨fun x => Quotient.mk (cSetoid X A) (.inl x), continuous_quot_mk.comp continuous_inl⟩
private lemma cMap_in {A : Set X} {a : X} (ha : a ∈ A) : cMap X A a = cBase X
    A := @sound _ (cSetoid X A) _ _ (.inr ⟨.inl ⟨a, ha, rfl⟩, .inr rfl⟩)
private lemma cEq_iff {A : Set X} {x : X} : cMap X A x = cBase X A ↔ x ∈ A :=
  ⟨fun h => by rcases Quotient.exact h with h | ⟨⟨_, hm, h⟩ | h, _⟩ <;> cases h; exact hm,
   cMap_in⟩
private def cLift {A : Set X} (g : C(X, Y)) (y₀ : Y) (hA : ∀ a ∈ A, g a = y₀) : C(ColPt
    X A, Y) :=
  have h0 : ∀ w ∈ Sum.inl '' A ∪ ({.inr ()} : Set (X ⊕ Unit)), Sum.elim g (fun _ => y₀) w = y₀ := by
    rintro _ (⟨a, ha, rfl⟩ | rfl); exacts [hA a ha, rfl]
  ⟨Quotient.lift (Sum.elim g fun _ => y₀) fun u v h =>
      h.elim (· ▸ rfl) fun ⟨hu, hv⟩ => (h0 u hu).trans (h0 v hv).symm,
    (g.2.sumElim continuous_const).quotient_lift _⟩
private lemma t2_of_sep (h : ∀ a b : Y, a ≠ b → ∃ f : C(Y, ℝ), f a ≠ f b) : T2Space Y :=
  ⟨fun _ _ hab => let ⟨f, hf⟩ := h _ _ hab; let ⟨U, V, hU, hV, ha, hb, hd⟩ := t2_separation hf
    ⟨f ⁻¹' U, f ⁻¹' V, hU.preimage f.2, hV.preimage f.2, ha, hb, hd.preimage f⟩⟩
private lemma t2_collapsePt [CompactSpace X] [T2Space X] {A : Set X} (hA : IsClosed A) :
    T2Space (ColPt X A) :=
  t2_of_sep fun p q => inductionOn₂ p q fun u v hne => by
    have sep (x) (S : Set X) (hS : IsClosed S) (hAS : A ⊆ S) (hx : x ∉ S) :
        ∃ f : C(ColPt X A, ℝ), f (cMap X A x) = 1 ∧ (∀ y ∈ S, f (cMap X A y) = 0)
          ∧ f (cBase X A) = 0 :=
      let ⟨g, h0, h1, _⟩ := exists_continuous_zero_one_of_isClosed hS isClosed_singleton
        (disjoint_singleton_right.mpr hx)
      ⟨cLift g 0 fun _ ha => h0 (hAS ha), h1 rfl, fun _ hy => h0 hy, rfl⟩
    rcases u with x | ⟨⟩ <;> rcases v with y | ⟨⟩
    · by_cases hx : x ∈ A
      · obtain ⟨f, h1, h0, _⟩ := sep y A hA Subset.rfl fun hy =>
          hne ((cMap_in hx).trans (cMap_in hy).symm)
        exact ⟨f, fun e => one_ne_zero ((h1.symm.trans e.symm).trans (h0 x hx))⟩
      · obtain ⟨f, h1, h0, _⟩ := sep x ({y} ∪ A) (isClosed_singleton.union hA) subset_union_right
          fun h => h.elim (fun e => hne (congr_arg (cMap X A) e)) hx
        exact ⟨f, fun e => one_ne_zero ((h1.symm.trans e).trans (h0 y (.inl rfl)))⟩
    · obtain ⟨f, h1, _, hb⟩ := sep x A hA Subset.rfl fun h => hne (cMap_in h)
      exact ⟨f, fun e => one_ne_zero ((h1.symm.trans e).trans hb)⟩
    · obtain ⟨f, h1, _, hb⟩ := sep y A hA Subset.rfl fun h => hne (cMap_in h).symm
      exact ⟨f, fun e => one_ne_zero ((h1.symm.trans e.symm).trans hb)⟩
    · exact (hne rfl).elim
private def collapseHomeo [CompactSpace X] [T2Space X] [T2Space Y] {A : Set X} (hA : IsClosed A) (f
    : C(X, Y)) (y₀ : Y) (h0 : ∀ x, f x = y₀ ↔ x ∈ A) (hsurj : ∀ y, y ≠ y₀ → ∃ x, f x = y) (hinj : ∀
    x₁ x₂, x₁ ∉ A → f x₁ = f x₂ → x₁ = x₂) : ColPt X A ≃ₜ Y :=
  have := t2_collapsePt hA; let F := cLift f y₀ fun a ha => (h0 a).mpr ha
  F.2.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F
    ⟨fun q₁ q₂ => inductionOn₂ q₁ q₂ fun u v h => by
      classical
      rcases u with x₁ | ⟨⟩ <;> rcases v with x₂ | ⟨⟩
      · exact if h1 : x₁ ∈ A then (cMap_in h1).trans (cMap_in ((h0 x₂).mp
          (h.symm.trans ((h0 x₁).mpr h1)))).symm
        else congr_arg (cMap X A) (hinj x₁ x₂ h1 h)
      · exact cMap_in ((h0 x₁).mp h)
      · exact (cMap_in ((h0 x₂).mp h.symm)).symm
      · rfl,
     fun y => by
      classical exact if hy : y = y₀ then ⟨cBase X A, hy.symm⟩
        else let ⟨x, hx⟩ := hsurj y hy; ⟨cMap X A x, hx⟩⟩)
private def inMap (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
private lemma exact_col [CompactSpace X] [T2Space X] {A : Set X} (hA : IsClosed A) (x : KGrp
    X) : kMap (inMap A) x = 0 ↔
      ∃ y ∈ KRed (ColPt X A) (cBase X A), kMap (cMap X A) y = x := by
  refine ⟨fun hx => ?_, fun ⟨y, hy, hx⟩ =>
    hx ▸ (kMap_comp ..).trans (kMap_const0 ((cMap X A).comp (inMap A)) (fun a =>
      cMap_in a.2) hy)⟩
  obtain ⟨E₀, r₀, rfl⟩ := kGroup_eq_kOf_sub_triv x
  obtain ⟨k, hk⟩ := kOf_eq_iff.mp (sub_eq_zero.mp (by rwa [map_sub] at hx))
  let E := E₀.dsum (.triv X k); let r := r₀ + k; let m := E.n + r
  obtain ⟨A₁, B₁, hA₁, hB₁, pA₁, pB₁, hBA, hAB⟩ := hk.trans (idemIso_triv_add A r₀ k)
  have hAE (a : A) : A₁ a * E.P a.1 = A₁ a := idem_right_absorb (E.idem a.1) (pA₁ a)
  have hEB (a : A) : E.P a.1 * B₁ a = B₁ a := idem_left_absorb (E.idem a.1) (pB₁ a)
  have hA1 (a : A) : A₁ a * (1 - E.P a.1) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hAE, sub_self]
  let U (a : A) : SqMat m :=
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 - E.P a.1) (B₁ a) (A₁ a) 0)
  have hU2 (a : A) : U a * U a = 1 := by
    have h1 : (1 - E.P a.1) * (1 - E.P a.1) + B₁ a * A₁ a = 1 := by
      rw [E.compl.idem a.1, show B₁ a * A₁ a = E.P a.1 from hBA a, sub_add_cancel]
    have h2 : (1 - E.P a.1) * B₁ a = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hEB, sub_self]
    simp only [U, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, h1, h2, hA1, show A₁ a *
      B₁ a = 1 from hAB a, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    exact matDsum_one E.n r
  have hUc (a : A) : U a * mDsum (E.P a.1) (0 : Matrix (Fin r) _ ℂ) * U a = mDsum 0 1 := by
    simp [U, mRectSum, submatrix_mul_equiv, fromBlocks_multiply, sub_mul, E.idem, hAE, hA1, show
      A₁ a * B₁ a = 1 from hAB a]
  have hUct : Continuous U := cont_blocks
    (continuous_const.sub (E.cont.comp continuous_subtype_val)) hB₁ hA₁
    (continuous_const : Continuous fun _ : A => (0 : SqMat r))
  have hUe (i j) : ∃ g : X → ℂ, Continuous g ∧ ∀ a : A, g a.1 = U a i j := by
    have := cEntry hUct i j
    obtain ⟨gr, hgr⟩ := ContinuousMap.exists_restrict_eq hA ⟨fun a => (U a i j).re, by fun_prop⟩
    obtain ⟨gi, hgi⟩ := ContinuousMap.exists_restrict_eq hA ⟨fun a => (U a i j).im, by fun_prop⟩
    exact ⟨fun x => gr x + gi x * .I, by fun_prop, fun a => by
      exact (congr_arg₂ (fun u v : ℝ => (u : ℂ) + v * .I) (congr_arg (· a) hgr)
        (congr_arg (· a) hgi)).trans (Complex.re_add_im _)⟩
  choose V0 hV0 hV0a using hUe; let V (x : X) : SqMat m := (V0 · · x)
  have hVc : Continuous V := continuous_matrix hV0
  have hVa (a : A) : V a.1 = U a := ext fun i j => hV0a i j a
  let up (M : SqMat m) : SqMat (m + m) := reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 M 0 1)
  let lo (M : SqMat m) : SqMat (m + m) := reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 M 1)
  have hup (M) : up (-M) * up M = 1 := by
    simp [up, submatrix_mul_equiv, fromBlocks_multiply, ← matDsum_one]
  have hlo (M) : lo (-M) * lo M = 1 := by
    simp [lo, submatrix_mul_equiv, fromBlocks_multiply, ← matDsum_one]
  let W (M) := up M * lo (1 - M) * up (-1) * lo (1 - M)
  let Wi (M) := lo (-(1 - M)) * up 1 * lo (-(1 - M)) * up (-M)
  have hWW (M) : Wi M * W M = 1 := by
    simp only [W, Wi, mul_assoc]; rw [← mul_assoc (up (-M)), hup, one_mul,
      ← mul_assoc (lo _) (lo _), hlo, one_mul, ← mul_assoc (up 1),
      show up 1 * up (-1) = 1 by simpa using hup (-1), one_mul, hlo]
  have hWi {M} (hM : M * M = 1) : W M = mDsum M M := by
    have hm : M * (1 - M) = M - 1 := by rw [mul_sub, mul_one, hM]
    simp only [W, up, lo, mRectSum, reindex_fromBlocks_mul, fromBlocks_multiply, mul_zero,
      add_zero, zero_add, mul_one, one_mul, mul_neg, hm, show 1 + (M - 1) = M by abel,
      neg_add_cancel, zero_mul, show -(1 - M) + 1 = M by abel, show 1 - M + (M - 1) = 0 by abel]
  have h1V : Continuous fun x => 1 - V x := continuous_const.sub hVc
  have hWc : Continuous (W ∘ V) := cMatMul (cMatMul (cMatMul
    (cont_blocks continuous_const hVc continuous_const continuous_const)
    (cont_blocks continuous_const continuous_const h1V continuous_const))
    continuous_const) (cont_blocks continuous_const continuous_const h1V continuous_const)
  have hWic : Continuous (Wi ∘ V) := cMatMul (cMatMul (cMatMul
    (cont_blocks continuous_const continuous_const h1V.neg continuous_const)
    continuous_const)
    (cont_blocks continuous_const continuous_const h1V.neg continuous_const))
    (cont_blocks continuous_const hVc.neg continuous_const continuous_const)
  let zB (s : ℕ) : KBundle X := ⟨s, fun _ => 0, continuous_const, fun _ => mul_zero 0⟩
  let E₁ := (E.dsum (zB r)).dsum (zB m)
  let Q₁ : SqMat (m + m) := mDsum (mDsum (0 : Matrix (Fin E.n) _ ℂ) 1) 0
  have hQ₁ : Q₁ * Q₁ = Q₁ := by
    dsimp only [Q₁]; rw [matDsum_mul, matDsum_mul, mul_zero, mul_one, mul_zero]
  let fP := cLift ⟨fun x => W (V x) * E₁.P x * Wi (V x),
      cMatMul (cMatMul hWc E₁.cont) hWic⟩ Q₁ fun a ha => by
    have hu := hU2 ⟨a, ha⟩
    have hi : Wi (U ⟨a, ha⟩) = mDsum (U ⟨a, ha⟩) (U ⟨a, ha⟩) := by
      rw [← mul_one (Wi _), ← matDsum_one m m, ← hu, ← matDsum_mul, ← hWi hu, ← mul_assoc, hWW,
        one_mul]
    change W (V a) * mDsum (mDsum (E.P a) 0) 0 * Wi (V a) = Q₁
    rw [hVa ⟨a, ha⟩, hWi hu, hi, matDsum_mul, matDsum_mul, mul_zero, zero_mul, hUc ⟨a, ha⟩]
  have hEi (x) : fP (cMap X A x) * fP (cMap X A x) = fP (cMap X A x) := by
    change W (V x) * E₁.P x * Wi (V x) * (W (V x) * E₁.P x * Wi (V x)) = W (V x) * E₁.P x * Wi (V x)
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Wi (V x)), ← Matrix.mul_assoc (Wi (V x)), hWW,
      Matrix.one_mul, ← Matrix.mul_assoc (W (V x) * E₁.P x), Matrix.mul_assoc (W (V x)), E₁.idem]
  let Eb : KBundle (ColPt X A) := ⟨m + m, fP, fP.2, ind (Sum.rec hEi fun _ => hQ₁)⟩
  let Qb : KBundle (ColPt X A) := ⟨m + m, fun _ => Q₁, continuous_const, fun _ => hQ₁⟩
  refine ⟨kOf Eb - kOf Qb, by
    change kUnitEquiv (kMap _ (kOf Eb - kOf Qb)) = 0
    rw [map_sub, kMap_kOf, kMap_kOf, show Eb.pullback _ = Qb.pullback _ from rfl, sub_self,
      map_zero], ?_⟩
  rw [map_sub, kMap_kOf, kMap_kOf, ← kOf_conj_iso (E := E₁) (F := Eb.pullback (cMap X A)) rfl
      _ _ hWc hWic (fun x => hWW (V x)) (fun _ => rfl),
      show Qb.pullback (cMap X A) = ((zB E.n).dsum (.triv X r)).dsum (zB m) from rfl]
  have hzB (s) : kOf (zB s) = 0 := kOf_zero_bundle fun _ => rfl
  simp only [E₁, E, r, kOf_dsum, hzB, kOf_triv_natCast, Nat.cast_add]; ring

end

/-! ## Section 2: Cyclic Power Operations and Adams Operations `ψ²` and `ψ³` -/

noncomputable section
open Quotient (ind inductionOn sound)
open KBundle (triv dsum tmul)
open Fintype (equivFin)
open Matrix Finset
open scoped unitInterval
open Equiv (symm_apply_apply apply_symm_apply)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private abbrev mkIdxBundle {ι : Type} [Fintype ι] (P : X → Matrix ι ι ℂ) (hc : Continuous P) (hi : ∀
    x, P x * P x = P x) : KBundle X :=
  let e := equivFin ι
  ⟨Fintype.card ι, fun x => reindex e e (P x), continuous_matrix fun i j => cEntry hc (e.symm i)
    (e.symm j),
    fun x => by simp [submatrix_mul_equiv, hi]⟩
private def kIdx {ι : Type} [Fintype ι] (P : X → Matrix ι ι ℂ) : KGrp X := by
  classical
  exact if h : Continuous P ∧ ∀ x, P x * P x = P x then kOf (mkIdxBundle P h.1 h.2) else 0
private lemma kIdx_eq {ι : Type} [Fintype ι] {P : X → Matrix ι ι ℂ} (hc : Continuous P) (hi : ∀ x, P
    x * P x = P x) : kIdx P = kOf (mkIdxBundle P hc hi) := dif_pos ⟨hc, hi⟩
private lemma kIdx_zero {ι : Type} [Fintype ι] {P : X → Matrix ι ι ℂ} (h0 : ∀ x, P x = 0) : kIdx P =
    0 := by
  classical
  exact if h : Continuous P ∧ ∀ x, P x * P x = P x then (kIdx_eq h.1 h.2).trans
    (kOf_zero_bundle fun x => ext fun _ _ => by simp [h0 x]) else dif_neg h
private lemma kIdx_iso {ι κ : Type} [Fintype ι] [Fintype κ] {P : X → Matrix ι ι ℂ} {Q : X → Matrix κ
    κ ℂ} (hcP : Continuous P) (hcQ : Continuous Q) (u : X → Matrix κ ι ℂ) (v : X → Matrix ι κ ℂ) (hu
    : Continuous u) (hv : Continuous v) (hvu : ∀ x, v x * u x = P x) (huv : ∀ x, u x * v x = Q x)
    (hiP : ∀ x, P x * P x = P x) (hiQ : ∀ x, Q x * Q x = Q x) : kIdx P = kIdx Q := by
  have pr {α β : Type} [Fintype α] [Fintype β] {R : Matrix α α ℂ} {S : Matrix β β ℂ}
      {a : Matrix β α ℂ} {b : Matrix α β ℂ} (hR : R * R = R) (hS : S * S = S)
      (hba : b * a = R) (hab : a * b = S) :
      S * (S * a * R) * R = S * a * R ∧ R * b * S * (S * a * R) = R :=
    ⟨by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hS, Matrix.mul_assoc, hR], by
      calc R * b * S * (S * a * R) = R * (b * ((S * S) * a) * R) := by simp [Matrix.mul_assoc]
        _ = R * ((b * a) * (b * a) * R) := by rw [hS, ← hab]; simp [Matrix.mul_assoc]
        _ = R := by simp [hba, hR]⟩
  rw [kIdx_eq hcP hiP, kIdx_eq hcQ hiQ]; let e₁ := equivFin ι; let e₂ := equivFin κ
  exact kOf_iso ⟨fun x => reindex e₂ e₁ (Q x * u x * P x), fun x => reindex e₁ e₂ (P x * v x *
    Q x), continuous_matrix fun _ _ => cEntry (cMatMul (cMatMul hcQ hu) hcP)
    _ _, continuous_matrix fun _ _ => cEntry (cMatMul (cMatMul hcP hv) hcQ)
    _ _,
    fun x => by dsimp [mkIdxBundle, e₁, e₂]; simp only [submatrix_mul_equiv,
                  (pr (hiP x) (hiQ x) (hvu x) (huv x)).1],
    fun x => by dsimp [mkIdxBundle, e₁, e₂]; simp only [submatrix_mul_equiv,
                  (pr (hiQ x) (hiP x) (huv x) (hvu x)).1],
    fun x => by dsimp [mkIdxBundle, e₁, e₂]; simp only [submatrix_mul_equiv,
                  (pr (hiP x) (hiQ x) (hvu x) (huv x)).2],
    fun x => by dsimp [mkIdxBundle, e₁, e₂]; simp only [submatrix_mul_equiv,
                  (pr (hiQ x) (hiP x) (huv x) (hvu x)).2]⟩
private lemma kIdx_fin {n : ℕ} {P : X → SqMat n} (hc : Continuous P) (hi : ∀ x, P x * P x = P x) :
    kIdx P = kOf ⟨n, P, hc, hi⟩ :=
  (kIdx_eq hc hi).trans (kOf_iso (.of_perm (equivFin (Fin n)).symm
    fun _ _ _ => by simp [mkIdxBundle]))
private lemma kIdx_embed {α β : Type} [Fintype α] [Fintype β] {f : α → β} (hf : Function.Injective
    f) {Q : X → Matrix α α ℂ} {P : X → Matrix β β ℂ} (hcQ : Continuous Q) (hiQ : ∀ x, Q x * Q x = Q
    x) (hPQ : ∀ x a₁ a₂, P x (f a₁) (f a₂) = Q x a₁ a₂) (h0 : ∀ x b₁ b₂, (¬∃ a, f a = b₁) ∨ (¬∃ a, f
    a = b₂) → P x b₁ b₂ = 0) : kIdx P = kIdx Q := by
  classical
  let K : Matrix α β ℂ := of fun a b => if f a = b then 1 else 0
  have hKK : K * Kᵀ = 1 := ext fun a₁ a₂ => by
    by_cases h : a₁ = a₂ <;> simp [K, mul_apply, one_apply, h, hf.eq_iff]
  have hPK (x) : P x = Kᵀ * Q x * K := ext fun b₁ b₂ => by
    simp only [K, mul_apply, transpose_apply, of_apply, ite_mul, one_mul, zero_mul, mul_ite,
      mul_one, mul_zero]
    by_cases h1 : ∃ a, f a = b₁ <;> by_cases h2 : ∃ a, f a = b₂
    · rcases h1 with ⟨a₁, rfl⟩; rcases h2 with ⟨a₂, rfl⟩
      simp [hf.eq_iff, hPQ]
    exacts [(h0 x _ _ (.inr h2)).trans (sum_eq_zero fun a _ => if_neg fun e => h2 ⟨a, e⟩).symm,
      (h0 x _ _ (.inl h1)).trans (sum_eq_zero fun _ _ => by
        split_ifs; exacts [sum_eq_zero fun a _ => if_neg fun e => h1 ⟨a, e⟩, rfl]).symm,
      (h0 x _ _ (.inr h2)).trans (sum_eq_zero fun a _ => if_neg fun e => h2 ⟨a, e⟩).symm]
  exact kIdx_iso ((cMatMul (cMatMul continuous_const hcQ)
      continuous_const).congr fun x => (hPK x).symm) hcQ (fun x => Q x * K) (fun x => Kᵀ * Q x)
    (cMatMul hcQ continuous_const) (cMatMul continuous_const hcQ)
    (fun x => by rw [← Matrix.mul_assoc, Matrix.mul_assoc Kᵀ, hiQ, ← hPK x])
    (fun x => by rw [Matrix.mul_assoc, ← Matrix.mul_assoc K, hKK, Matrix.one_mul, hiQ])
    (fun x => by rw [hPK x, Matrix.mul_assoc, ← Matrix.mul_assoc K, ← Matrix.mul_assoc K, hKK,
                   Matrix.one_mul, ← Matrix.mul_assoc (Kᵀ * Q x), Matrix.mul_assoc Kᵀ, hiQ])
    hiQ
private lemma kIdx_eqv {ι κ : Type} [Fintype ι] [Fintype κ] {P : X → Matrix ι ι ℂ}
    {Q : X → Matrix κ κ ℂ} (hcQ : Continuous Q) (hiQ : ∀ x, Q x * Q x = Q x) (e : ι ≃ κ)
    (hPQ : ∀ x i j, P x i j = Q x (e i) (e j)) : kIdx P = kIdx Q :=
  kIdx_embed e.symm.injective hcQ hiQ (fun x _ _ => by simp [hPQ x]) fun _ _ _ h =>
    h.elim (fun h => (h ⟨_, e.symm_apply_apply _⟩).elim) fun h => (h ⟨_, e.symm_apply_apply _⟩).elim
private lemma kIdx_tmul {ι κ : Type} [Fintype ι] [Fintype κ] {P : X → Matrix ι ι ℂ} {Q : X → Matrix
    κ κ ℂ} (hcP : Continuous P) (hiP : ∀ x, P x * P x = P x) (hcQ : Continuous Q) (hiQ : ∀ x, Q x *
    Q x = Q x) : kIdx P * kIdx Q = kIdx fun x => of fun (p : ι × κ) q => P x p.1 q.1 * Q x p.2 q.2
    := by
  let R (x) : Matrix (ι × κ) (ι × κ) ℂ := of fun p q => P x p.1 q.1 * Q x p.2 q.2
  have hcR : Continuous R :=
    continuous_matrix fun p q => (cEntry hcP p.1 q.1).mul (cEntry hcQ p.2 q.2)
  have hiR (x) : R x * R x = R x := ext fun p q => by
    simp only [R, mul_apply, of_apply, Fintype.sum_prod_type, mul_mul_mul_comm, ← sum_mul_sum]
    simp only [← mul_apply, hiP, hiQ]
  rw [kIdx_eq hcP hiP, kIdx_eq hcQ hiQ, kIdx_eq hcR hiR, ← kOf_tmul]
  exact kOf_iso (.of_perm (finProdFinEquiv.symm.trans (((equivFin ι).symm.prodCongr
    (equivFin κ).symm).trans
      (equivFin (ι × κ)))) fun _ _ _ => by simp [tmul, matRectKron, R])
private lemma kIdx_orth_sum {ι α : Type} [Fintype ι] (s : Finset α) (P : α → X → Matrix ι ι ℂ) (hc :
    ∀ a ∈ s, Continuous (P a)) (hi : ∀ a ∈ s, ∀ x, P a x * P a x = P a x) (ho : ∀ a ∈ s, ∀ b ∈ s, a
    ≠ b → ∀ x, P a x * P b x = 0) : kIdx (fun x => ∑ a ∈ s, P a x) = ∑ a ∈ s, kIdx (P a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using kIdx_zero fun _ => rfl
  | @insert a t ha ih =>
    have hct (b) (hb : b ∈ t) := hc b (mem_insert_of_mem hb)
    have hit (b) (hb : b ∈ t) := hi b (mem_insert_of_mem hb)
    have hot (b) (hb : b ∈ t) (c) (hc' : c ∈ t) :=
      ho b (mem_insert_of_mem hb) c (mem_insert_of_mem hc')
    have ha0 := mem_insert_self a t; let Q (x) := ∑ b ∈ t, P b x
    have hcA := hc a ha0; have hiA := hi a ha0; have hcQ := continuous_finsetSum t hct
    have hiQ (x) : Q x * Q x = Q x := by
      simp_rw [Q, sum_mul, mul_sum]; exact sum_congr rfl fun b hb =>
        (sum_eq_single b (fun c hc' h => hot b hb c hc' h.symm x) (by simp [hb])).trans (hit b hb x)
    have hAQ (x) : P a x * Q x = 0 := by
      rw [mul_sum]; exact sum_eq_zero fun b hb => ho a ha0 b (mem_insert_of_mem hb)
        (by rintro rfl; exact ha hb) x
    have hQA (x) : Q x * P a x = 0 := by
      rw [sum_mul]; exact sum_eq_zero fun b hb => ho b (mem_insert_of_mem hb) a ha0
        (by rintro rfl; exact ha hb) x
    let B (x) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks (P a x) 0 0 (Q x)
    have hcB : Continuous B := continuous_matrix fun r s => by
      cases r <;> cases s <;>
        first | exact cEntry hcA _ _ | exact cEntry hcQ _ _ | exact continuous_const
    have hiB (x) : B x * B x = B x := by simp [B, fromBlocks_multiply, hiA, hiQ]
    rw [sum_insert ha, ← ih hct hit hot, show (fun x => ∑ i ∈ insert a t, P i x) = fun x => P a x +
      Q x from funext fun _ =>
        sum_insert ha, kIdx_iso (P := fun x => P a x + Q x) (hcA.add hcQ) hcB
        (fun x => of fun r c => Sum.casesOn r (P a x · c) (Q x · c))
        (fun x => of fun c r => Sum.casesOn r (P a x c ·) (Q x c ·))
        (continuous_matrix fun r c => Sum.casesOn r (cEntry hcA · c) (cEntry hcQ · c))
        (continuous_matrix fun c r => Sum.casesOn r (cEntry hcA c ·) (cEntry hcQ c ·))
        (fun x => ext fun _ _ => by
          simp only [mul_apply, of_apply, Fintype.sum_sum_type]
          simp only [← mul_apply, hiA, hiQ, Matrix.add_apply])
        (fun x => ext fun r s => by
          cases r <;> cases s <;>
            (simp only [B, mul_apply, of_apply]; simp [← mul_apply, hiA, hiQ, hAQ, hQA]))
        (fun x => by simp [add_mul, mul_add, hiA, hiQ, hAQ, hQA]) hiB, kIdx_eq hcB hiB,
      kIdx_eq hcA hiA, kIdx_eq hcQ hiQ, ← kOf_dsum]
    let e₁ := equivFin ι
    exact kOf_iso (.of_perm ((equivFin (ι ⊕ ι)).symm.trans
      ((e₁.sumCongr e₁).trans finSumFinEquiv)) fun _ i j => by
        obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective i <;>
          obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective j
        all_goals
          simp only [dsum, mRectSum, B, reindex_apply, submatrix_apply,
            Equiv.symm_trans_apply, Equiv.symm_symm, symm_apply_apply, Equiv.sumCongr_symm,
            Equiv.sumCongr_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
            fromBlocks_apply₂₂, Matrix.zero_apply]; rfl)
private def zet (d : ℕ) (z : ℤ) : ℂ := Complex.exp (2 * Real.pi * .I * z / d)
private lemma zet_zero (d : ℕ) : zet d 0 = 1 := by simp [zet]
private lemma zet_add (d : ℕ) (a b : ℤ) : zet d (a + b) = zet d a * zet d b := by
  rw [zet, zet, zet, ← Complex.exp_add]; congr 1; push_cast; ring
private lemma zet_eq_one_iff (d : ℕ) [NeZero d] (z : ℤ) : zet d z = 1 ↔ (d : ℤ) ∣ z := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => by
    simp [hk, zet, show 2 * (Real.pi : ℂ) * .I * (d * k) / d = k * (2 * Real.pi * .I) by
      field_simp [hd], Complex.exp_int_mul_two_pi_mul_I]⟩
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨k, (Int.cast_inj (α := ℂ)).mp <| mul_left_cancel₀
    (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 : ℂ) * Real.pi * .I ≠ 0) ?_⟩
  have := congr_arg (· * (d : ℂ)) hk; rw [div_mul_cancel₀ _ hd] at this
  push_cast; linear_combination this
private lemma zet_congr (d : ℕ) [NeZero d] {a b : ℤ} (h : (d : ℤ) ∣ a - b) : zet d a = zet d b := by
  rw [show a = a - b + b by ring, zet_add, (zet_eq_one_iff d _).mpr h, one_mul]
private lemma zet_mul_left (c d : ℕ) [NeZero c] (z : ℤ) : zet (c * d) (c * z) = zet d z := by
  simp only [zet, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]; congr 1
  field_simp [show (c : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne c)]
private lemma zet_zmod (d : ℕ) [NeZero d] (r : ℤ) (j : ZMod d) (k : ℤ) (hk : (k : ZMod d) = j) : zet
    d (r * k) = zet d (r * j.val) := zet_congr d <| mul_sub r k j.val ▸ dvd_mul_of_dvd_right
    ((ZMod.intCast_eq_intCast_iff_dvd_sub j.val k d).mp (by simp [hk])) r
private lemma zet_geom (d : ℕ) [NeZero d] (m : ℤ) : (∑ j : ZMod d, zet d (m * j.val)) = if (d : ℤ) ∣
    m then (d : ℂ) else 0 := by
  split_ifs with h; · simp [(zet_eq_one_iff d _).mpr (dvd_mul_of_dvd_left h _)]
  refine mul_left_cancel₀ (sub_ne_zero.mpr (mt (zet_eq_one_iff d m).mp h)) ?_
  have hs (j : ZMod d) : zet d m * zet d (m * j.val) = zet d (m * (j + 1).val) :=
    (zet_add d m _).symm.trans <|
      (congr_arg (zet d) (by ring : m + m * j.val = m * (j.val + 1))).trans
        (zet_zmod d m (j + 1) (j.val + 1) (by simp))
  rw [mul_zero, sub_mul, one_mul, mul_sum, sum_congr rfl fun j _ => hs j, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod d)) fun j : ZMod d => zet d (m * j.val)
private def shMat (d : ℕ) [NeZero d] {α : Type} [Fintype α] [DecidableEq α] (k : ZMod d) : Matrix
    (ZMod d → α) (ZMod d → α) ℂ := of fun u v => if (fun i => u (i + k)) = v then 1 else 0
private lemma shiftMat_mul_apply (d : ℕ) [NeZero d] {α β : Type} [Fintype α] [DecidableEq α] (k :
    ZMod d) (A : Matrix (ZMod d → α) β ℂ) (u v) : (shMat (α := α) d k * A) u v = A (fun i => u (i
    + k)) v := by simp [mul_apply, shMat]
private lemma mul_shiftMat_apply (d : ℕ) [NeZero d] {α β : Type} [Fintype α] [DecidableEq α] (k :
    ZMod d) (A : Matrix β (ZMod d → α) ℂ) (u v) : (A * shMat (α := α) d k) u v = A u (fun i => v
    (i - k)) := by
  have (w : ZMod d → α) : ((fun i => w (i + k)) = v) ↔ w = fun i => v (i - k) :=
    ⟨fun h => by subst h; ext; simp, fun h => by subst h; ext; simp⟩
  simp [mul_apply, shMat, this]
private lemma shiftMat_zero (d : ℕ) [NeZero d] {α : Type} [Fintype α] [DecidableEq α] : shMat (α
    := α) d 0 = 1 := ext fun _ _ => by simp [shMat, one_apply]
private lemma shiftMat_add (d : ℕ) [NeZero d] {α : Type} [Fintype α] [DecidableEq α] (j k : ZMod d)
    : shMat (α := α) d j * shMat d k = shMat d (j + k) :=
  ext fun _ _ => by rw [shiftMat_mul_apply]; simp [shMat, add_assoc, add_comm j k]
private lemma shiftMat_pow (d : ℕ) [NeZero d] {α : Type} [Fintype α] [DecidableEq α] (k : ZMod d) :
    ∀ n : ℕ, (shMat (α := α) d k) ^ n = shMat d (n * k)
  | 0 => by simp [shiftMat_zero]
  | n + 1 => by rw [pow_succ', shiftMat_pow d k n, shiftMat_add]; congr 1; push_cast; ring
private def tpow (d : ℕ) [NeZero d] {α β : Type} (M : Matrix α β ℂ) : Matrix (ZMod d → α) (ZMod d →
    β) ℂ := of fun u v => ∏ i, M (u i) (v i)
private lemma tpow_mul (d : ℕ) [NeZero d] {α β γ : Type} [Fintype β] (A : Matrix α β ℂ) (B : Matrix
    β γ ℂ) : tpow d (A * B) = tpow d A * tpow d B :=
  ext fun _ _ => by simp [tpow, mul_apply, Fintype.prod_sum, prod_mul_distrib]
private lemma cont_tpow {α β : Type} (d : ℕ) [NeZero d] {P : X → Matrix α β ℂ} (hc : Continuous P) :
    Continuous fun x => tpow d (P x) :=
  continuous_matrix fun u v => continuous_finsetProd _ fun i _ => cEntry hc (u i) (v i)
private lemma shiftMat_tpow (d : ℕ) [NeZero d] {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (k : ZMod d) (M : Matrix α β ℂ) : shMat d k * tpow d M = tpow d M * shMat
    d k := ext fun u v => by
  rw [shiftMat_mul_apply, mul_shiftMat_apply]
  exact Fintype.prod_equiv (Equiv.addRight k) _ _ fun _ => by simp
private def cOp (d : ℕ) [NeZero d] {α : Type} [Fintype α] [DecidableEq α] (r : ℤ) : Matrix (ZMod d
    → α) (ZMod d → α) ℂ := (d : ℂ)⁻¹ • ∑ j : ZMod d, zet d (-r * j.val) • shMat d j
private lemma shiftMat_cycOp (d : ℕ) [NeZero d] {α : Type} [Fintype α] [DecidableEq α] (k : ZMod d)
    (r : ℤ) : shMat (α := α) d k * cOp d r = zet d (r * k.val) • cOp d r := by
  dsimp only [cOp]
  rw [mul_smul_comm, smul_comm (zet d _), mul_sum, smul_sum (r := zet d _)]
  have h1 : (∑ j : ZMod d, shMat (α := α) d k * (zet d (-r * j.val) • shMat d j)) =
      ∑ j : ZMod d, zet d (-r * j.val) • shMat (α := α) d (k + j) :=
    sum_congr rfl fun j _ => by rw [mul_smul_comm, shiftMat_add]
  refine congr_arg ((d : ℂ)⁻¹ • ·) (h1.trans (Fintype.sum_equiv (Equiv.addLeft k) _ _ fun j => ?_))
  rw [Equiv.coe_addLeft, smul_smul, ← zet_zmod d (-r) (k + j) (k.val + j.val) (by simp), ← zet_add]
  exact congr_arg (· • _) (congr_arg (zet d) (by ring))
private lemma cOp_mul (d : ℕ) [NeZero d] {α : Type} [Fintype α] [DecidableEq α] (r₁ r₂ : ℤ) :
    cOp (α := α) d r₁ * cOp d r₂ = if (d : ℤ) ∣ r₂ - r₁ then cOp d r₂ else 0 := by
  rw [cOp, smul_mul_assoc, sum_mul]
  simp only [smul_mul_assoc, shiftMat_cycOp, smul_smul, ← zet_add,
    show ∀ j : ZMod d, -r₁ * (j.val : ℤ) + r₂ * j.val = (r₂ - r₁) * j.val from fun _ => by ring]
  rw [← sum_smul, zet_geom d (r₂ - r₁)]
  split_ifs <;> simp [smul_smul, inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℂ)).mpr (NeZero.ne d))]
private lemma cOp_sum (d : ℕ) [NeZero d] {α : Type} [Fintype α] [DecidableEq α] : (∑ r : ZMod d,
    cOp (α := α) d r.val) = 1 := by
  simp only [cOp, ← smul_sum]; rw [sum_comm]
  have ht (j : ZMod d) : (∑ r : ZMod d, zet d (-(r.val : ℤ) * j.val) • shMat (α := α) d j) =
      if j = 0 then (d : ℂ) • 1 else 0 := by
    rw [← sum_smul, sum_congr rfl fun r _ => congr_arg (zet d) (by ring :
      -(r.val : ℤ) * j.val = -j.val * r.val), zet_geom]
    by_cases hj : j = 0; · simp [hj, shiftMat_zero]
    rw [if_neg fun h => by
      have := Int.le_of_dvd (by have := mt (ZMod.val_eq_zero j).mp hj; omega) (dvd_neg.mp h)
      have := j.val_lt; omega, if_neg hj, zero_smul]
  simp_rw [ht]; simp [smul_smul, inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℂ)).mpr (NeZero.ne d))]
private lemma cycOp_tpow (d : ℕ) [NeZero d] {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (r : ℤ) (M : Matrix α β ℂ) : cOp d r * tpow d M = tpow d M * cOp d r := by
  simp only [cOp, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum, shiftMat_tpow]
private lemma comm_idem {ι : Type} [Fintype ι] {A B : Matrix ι ι ℂ} (hc : A * B = B * A) (hA : A * A
    = A) (hB : B * B = B) : A * B * (A * B) = A * B := by
  rw [mul_assoc, ← mul_assoc B, ← hc, mul_assoc, hB, ← mul_assoc, hA]
private lemma cIdem (d : ℕ) [NeZero d] (r : ℤ) (E : KBundle X) (x : X) : cOp d r * tpow d
    (E.P x) * (cOp d r * tpow d (E.P x)) = cOp d r * tpow d (E.P x) :=
  comm_idem (cycOp_tpow d r _) (by simp [cOp_mul]) (by rw [← tpow_mul, E.idem])
private def cycBdl (d : ℕ) [NeZero d] (r : ℤ) (E : KBundle X) : KBundle X :=
  mkIdxBundle (fun x => cOp d r * tpow d (E.P x))
    (cMatMul continuous_const (cont_tpow d E.cont)) (cIdem d r E)
private def kCyc (d : ℕ) [NeZero d] (r : ℤ) (E : KBundle X) : KGrp X :=
  kIdx fun x => cOp d r * tpow d (E.P x)
private lemma kCyc_eq (d : ℕ) [NeZero d] (r : ℤ) (E : KBundle X) : kCyc d r E = kOf (cycBdl d
    r E) := kIdx_eq (cMatMul continuous_const (cont_tpow d E.cont)) (cIdem d r E)
private lemma kCyc_iso (d : ℕ) [NeZero d] (r : ℤ) {E F : KBundle X} : KIso E F → kCyc d r E =
    kCyc d r F
  | ⟨u, v, hu, hv, _, _, hvu, huv⟩ =>
    have hq {A B} {w₁ : CMat B A} {w₂ : CMat A B}
        {P : SqMat A}
        (hw : w₂ * w₁ = P) : cOp (α := Fin A) d r * tpow d w₂ * (cOp (α := Fin B) d r *
          tpow d w₁) = cOp d r * tpow d P := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (tpow d w₂), ← cycOp_tpow, Matrix.mul_assoc,
        ← tpow_mul, hw, ← Matrix.mul_assoc, cOp_mul, if_pos (by simp)]
    kIdx_iso (cMatMul continuous_const (cont_tpow d E.cont)) (cMatMul
      continuous_const (cont_tpow d F.cont)) (fun x => cOp d r * tpow d (u x)) (fun x => cOp d r
      * tpow d (v x))
      (cMatMul continuous_const (cont_tpow d hu))
      (cMatMul continuous_const (cont_tpow d hv))
      (fun x => hq (hvu x)) (fun x => hq (huv x)) (cIdem d r E) (cIdem d r F)
private def gCyc {ι : Type} [Fintype ι] [DecidableEq ι] (a : ℕ) [NeZero a] (r : ℤ) (S : Matrix ι ι
    ℂ) : Matrix ι ι ℂ := (a : ℂ)⁻¹ • ∑ j : ZMod a, zet a (-r * j.val) • S ^ j.val
private lemma pow_mod_of_eq_one {ι : Type} [Fintype ι] [DecidableEq ι] {a : ℕ} {S : Matrix ι ι ℂ}
    (hSa : S ^ a = 1) (n : ℕ) : S ^ n = S ^ (n % a) := by
  conv_lhs => rw [← Nat.div_add_mod n a, pow_add, pow_mul, hSa, one_pow, one_mul]
private lemma genCyc_idem {ι : Type} [Fintype ι] [DecidableEq ι] (a : ℕ) [NeZero a] (r : ℤ) {S :
    Matrix ι ι ℂ} (hSa : S ^ a = 1) : gCyc a r S * gCyc a r S = gCyc a r S := by
  have ha : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne a)
  rw [gCyc, smul_mul_assoc, mul_smul_comm, smul_smul, sum_mul]
  simp only [mul_sum, smul_mul_assoc, mul_smul_comm, ← pow_add]
  refine (congr_arg (fun M : Matrix ι ι ℂ => ((a : ℂ)⁻¹ * (a : ℂ)⁻¹) • M) (sum_congr rfl fun j _ =>
    Fintype.sum_equiv (Equiv.addLeft j) _ (fun k : ZMod a => zet a (-r * k.val) • S ^ k.val) fun m
      => ?_)).trans
    (by rw [sum_const, card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
          _root_.mul_assoc, inv_mul_cancel₀ ha, mul_one])
  rw [Equiv.coe_addLeft, smul_smul, pow_mod_of_eq_one hSa, ← ZMod.val_add, ← zet_add,
    ← zet_zmod a (-r) (j + m) (j.val + m.val) (by simp)]
  exact congr_arg (· • _) (congr_arg (zet a) (by ring))
private lemma orbit_cancel {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq
    β] (a : ℕ) [hp : Fact a.Prime] {P : X → Matrix ι ι ℂ} (hcP : Continuous P) (hiP : ∀ x, P x * P x
    = P x) (S : Matrix ι ι ℂ) (hSa : S ^ a = 1) (hSP : ∀ x, S * P x = P x * S) (B : (ZMod a → β) →
    Matrix ι ι ℂ) (hBm : ∀ t₁ t₂, B t₁ * B t₂ = if t₁ = t₂ then B t₁ else 0) (hBs : ∑ t, B t = 1)
    (hBP : ∀ t x, B t * P x = P x * B t) (hSB : ∀ t, S * B t = B (fun i => t (i - 1)) * S) (keep :
    (ZMod a → β) → Prop) [DecidablePred keep] (hkeep : ∀ t (k : ZMod a), keep (fun i => t (i - k)) ↔
    keep t) (Q₁ Q₂ : Matrix ι ι ℂ) (r₁ r₂ : ℤ) (hQ₁ : ∀ t, have : NeZero a := ⟨hp.1.ne_zero⟩
      Q₁ * B t = if keep t then gCyc a r₁ S * B t else 0)
    (hQ₂ : ∀ t, have : NeZero a := ⟨hp.1.ne_zero⟩
      Q₂ * B t = if keep t then gCyc a r₂ S * B t else 0) :
    have : NeZero a := ⟨hp.1.ne_zero⟩
    kIdx (fun x => Q₁ * P x) - kIdx (fun x => Q₂ * P x) = ∑ c : β, if keep (fun _ => c) then
        kIdx (fun x => B (fun _ => c) * (gCyc a r₁ S * P x)) -
          kIdx (fun x => B (fun _ => c) * (gCyc a r₂ S * P x)) else 0 := by
  classical
  have : NeZero a := ⟨hp.1.ne_zero⟩; have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
  have hSPp (n : ℕ) (x) : S ^ n * P x = P x * S ^ n := Nat.rec (by simp) (fun n ih => by
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, hSP, mul_assoc, ← pow_succ']) n
  have hRP (r x) : gCyc a r S * P x = P x * gCyc a r S := by
    simp only [gCyc, smul_mul_assoc, mul_smul_comm, sum_mul, mul_sum, hSPp]
  let sh (k : ZMod a) (t : ZMod a → β) : ZMod a → β := fun i => t (i - k)
  have hsh (j k : ZMod a) (t) : sh j (sh k t) = sh (k + j) t :=
    funext fun _ => congr_arg t (by ring)
  have hSBp (n : ℕ) (t) : S ^ n * B t = B (sh n t) * S ^ n := Nat.rec (by simp [sh]) (fun n ih => by
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, hSB, mul_assoc, ← pow_succ', show (fun i => sh (n :
      ZMod a) t (i - 1)) = sh (n + 1 : ℕ) t from
        (hsh 1 n t).trans (by push_cast; rfl)]) n
  let orb (t : ZMod a → β) := univ.image (sh · t)
  have hoe {t s} (hs : s ∈ orb t) : orb s = orb t := by
    obtain ⟨k, _, rfl⟩ := mem_image.mp hs; ext; simp only [orb, mem_image, mem_univ, true_and, hsh]
    exact ⟨fun ⟨j, h⟩ => ⟨k + j, h⟩, fun ⟨j, h⟩ => ⟨j - k, by simpa using h⟩⟩
  have cOrb (c : β) : orb (fun _ => c) = {fun _ => c} := by ext; simp [orb, sh, eq_comm]
  let orbs := univ.image orb; let OM (O : Finset (ZMod a → β)) := ∑ t ∈ O, B t
  have hOMm {O₁ O₂} (h1 : O₁ ∈ orbs) (h2 : O₂ ∈ orbs) :
      OM O₁ * OM O₂ = if O₁ = O₂ then OM O₁ else 0 := by
    obtain ⟨t₁, _, rfl⟩ := mem_image.mp h1; obtain ⟨t₂, _, rfl⟩ := mem_image.mp h2
    simp only [OM, sum_mul, mul_sum, hBm]; split_ifs with e
    · exact e ▸ sum_congr rfl fun t ht => by simp [ht]
    · exact sum_eq_zero fun _ m1 => sum_eq_zero fun _ m2 =>
        if_neg fun h => e (by rw [← hoe m1, ← hoe m2, h])
  have hOMs : ∑ O ∈ orbs, OM O = 1 := by
    rw [← hBs, ← sum_biUnion fun _ h1 _ h2 hne => disjoint_left.mpr fun _ m1 m2 => by
      obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, rfl⟩ := mem_image.mp h2
      exact hne ((hoe m1).symm.trans (hoe m2))]
    exact congr_arg (∑ t ∈ ·, B t) (Finset.ext fun t => ⟨fun _ => mem_univ t, fun _ =>
      mem_biUnion.mpr ⟨orb t, mem_image_of_mem _ (mem_univ t),
        mem_image.mpr ⟨0, mem_univ _, by simp [sh]⟩⟩⟩)
  have hOMP (O x) : OM O * P x = P x * OM O := by simp [OM, sum_mul, mul_sum, hBP]
  have hSO (n : ℕ) (t) : S ^ n * OM (orb t) = OM (orb t) * S ^ n := by
    simp only [OM, mul_sum, sum_mul, hSBp]
    exact sum_nbij' (sh n) (sh (-n))
      (fun _ hs => let ⟨k, _, e⟩ := mem_image.mp hs; e ▸ hsh (n : ZMod a) k t ▸
        mem_image_of_mem _ (mem_univ _))
      (fun _ hs => let ⟨k, _, e⟩ := mem_image.mp hs; e ▸ hsh (-(n : ZMod a)) k t ▸
        mem_image_of_mem _ (mem_univ _))
      (fun _ _ => by simp [sh]) (fun _ _ => by simp [sh]) fun _ _ => rfl
  have hRO (r t) : gCyc a r S * OM (orb t) = OM (orb t) * gCyc a r S := by
    simp only [gCyc, smul_mul_assoc, mul_smul_comm, sum_mul, mul_sum, hSO]
  have hQO {Q r} (hQ : ∀ s, Q * B s = if keep s then gCyc a r S * B s else 0) (t) :
      Q * OM (orb t) = if keep t then gCyc a r S * OM (orb t) else 0 := by
    have hk {s} (hs : s ∈ orb t) : keep s ↔ keep t :=
      let ⟨k, _, e⟩ := mem_image.mp hs; e ▸ hkeep t k
    simp only [OM, mul_sum, hQ]; split_ifs with ht
    exacts [sum_congr rfl fun _ hs => if_pos ((hk hs).mpr ht), sum_eq_zero fun _ hs => if_neg (mt
      (hk hs).mp ht)]
  have hiO (r t x) : OM (orb t) * (gCyc a r S * P x) * (OM (orb t) * (gCyc a r S * P x)) =
      OM (orb t) * (gCyc a r S * P x) :=
    comm_idem (by rw [← mul_assoc, ← hRO, mul_assoc, hOMP, ← mul_assoc])
      (by have ht : orb t ∈ orbs := mem_image_of_mem _ (mem_univ t); simp [hOMm ht ht])
      (comm_idem (hRP r x) (genCyc_idem a r hSa) (hiP x))
  have hsp (Q r) (hQ : ∀ s, Q * B s = if keep s then gCyc a r S * B s else 0) :
      kIdx (fun x => Q * P x) = ∑ O ∈ orbs, kIdx (fun x => Q * OM O * P x) := by
    rw [← kIdx_orth_sum orbs _ (fun _ _ => cMatMul continuous_const hcP)
      (fun O hO x => by obtain ⟨t, _, rfl⟩ := mem_image.mp hO; rw [hQO hQ t]; split_ifs
                        exacts [by simpa only [hRO, mul_assoc] using hiO r t x, by simp])
      fun O₁ h1 O₂ h2 hne x => by
        obtain ⟨t₁, _, rfl⟩ := mem_image.mp h1; obtain ⟨t₂, _, rfl⟩ := mem_image.mp h2
        rw [hQO hQ t₁, hQO hQ t₂]; split_ifs
        · calc gCyc a r S * OM (orb t₁) * P x * (gCyc a r S * OM (orb t₂) * P x)
              = gCyc a r S * ((OM (orb t₁) * OM (orb t₂)) * (P x * gCyc a r S * P x)) := by
                simp only [mul_assoc]; rw [← mul_assoc (gCyc a r S) (OM (orb t₂)), hRO,
                  mul_assoc (OM (orb t₂)), ← mul_assoc (P x) (OM _), ← hOMP]; simp [mul_assoc]
            _ = 0 := by rw [hOMm h1 h2, if_neg hne]; simp
        all_goals simp]
    simp [← sum_mul, ← mul_sum, hOMs]
  rw [hsp Q₁ r₁ hQ₁, hsp Q₂ r₂ hQ₂, ← sum_sub_distrib]
  let cEmb : β ↪ Finset (ZMod a → β) :=
    ⟨fun c => orb fun _ => c, fun _ _ h => by simpa [cOrb, funext_iff] using h⟩
  refine (sum_subset (fun _ h => let ⟨c, _, e⟩ := mem_map.mp h
      e ▸ mem_image_of_mem orb (mem_univ (fun _ => c)))
    fun O hO hn => ?_).symm.trans ((sum_map univ cEmb _).trans (sum_congr rfl fun c _ => by
      change kIdx (fun x => Q₁ * OM (orb fun _ => c) * P x) -
        kIdx (fun x => Q₂ * OM (orb fun _ => c) * P x) = _
      simp only [hQO hQ₁, hQO hQ₂]; split_ifs
      · rw [hRO r₁ (fun _ => c), hRO r₂ (fun _ => c)]; simp only [cOrb, OM, sum_singleton,
        mul_assoc]
      · simp [kIdx_zero]))
  obtain ⟨t, _, rfl⟩ := mem_image.mp hO; rw [hQO hQ₁, hQO hQ₂]; split_ifs; swap; · simp [kIdx_zero]
  have hinj : Function.Injective (sh · t) := fun j k hjk => by_contra fun hne => hn <| by
    have hd (m : ZMod a) : t (m - (k - j)) = t m := by
      simpa [sh, show m + j - k = m - (k - j) by ring] using (congr_fun hjk (m + j)).symm
    have hm (n : ℕ) : t (-(n : ZMod a) * (k - j)) = t 0 := Nat.rec (by simp)
      (fun n ih => (congr_arg t (by push_cast; ring)).trans ((hd _).trans ih)) n
    refine mem_map.mpr ⟨t 0, mem_univ _, congr_arg orb (funext fun i =>
      have hnd : ¬a ∣ (k - j).val := fun h => sub_ne_zero.mpr (Ne.symm hne)
        (ZMod.natCast_zmod_val (k - j) ▸ (ZMod.natCast_eq_zero_iff _ _).mpr h)
      let u := ZMod.unitOfCoprime _ (hp.1.coprime_iff_not_dvd.mpr hnd).symm
      (hm ((-i) * (u⁻¹ : (ZMod a)ˣ).1).val).symm.trans (congr_arg t (by
        rw [ZMod.natCast_zmod_val, ← neg_mul, neg_neg, _root_.mul_assoc,
          show (u⁻¹ : (ZMod a)ˣ).1 * (k - j) = 1 by simp [u], mul_one])))⟩
  have hsk : OM (orb t) = ∑ k : ZMod a, B (sh k t) := sum_image fun _ _ _ _ h => hinj h
  have hOB : OM (orb t) * B t = B t := by
    rw [hsk, sum_mul, sum_eq_single 0 (fun k _ hk => by
      rw [hBm, if_neg fun e => hk (hinj (by simpa [sh] using e))]) (by simp)]; simp [sh, hBm]
  have hiso (r : ℤ) : kIdx (fun x => gCyc a r S * OM (orb t) * P x) = kIdx (fun x => B t * P x) :=
    by
    let F (x) := gCyc a r S * OM (orb t) * P x
    have hiF (x) : F x * F x = F x := by simpa only [F, mul_assoc, hRO] using hiO r t x
    have hcF : Continuous F := cMatMul continuous_const hcP
    refine (kIdx_iso (cMatMul continuous_const hcP) hcF (fun x => F x * B t)
      (fun x => (a : ℂ) • (B t * F x)) (cMatMul hcF continuous_const)
      ((continuous_const (y := (a : ℂ))).smul (cMatMul continuous_const hcF))
      (fun x => ?_) (fun x => ?_)
      (fun x => comm_idem (hBP t x) (by simp [hBm]) (hiP x)) hiF).symm
    · rw [smul_mul_assoc, mul_assoc, ← mul_assoc (F x), hiF]
      simp only [F, gCyc, mul_assoc, ← hBP t x, ← mul_assoc (OM _), hOB, smul_mul_assoc,
        mul_smul_comm, smul_smul, mul_inv_cancel₀ ha0, one_smul, sum_mul, mul_sum]
      rw [sum_eq_single 0 (fun j _ hj => by
        rw [← mul_assoc (S ^ _), hSBp, ZMod.natCast_zmod_val, mul_assoc (B _),
          ← mul_assoc (B t) (B _), hBm, if_neg fun e => hj (hinj (by simpa [sh] using e.symm))]
        simp) (by simp)]
      simp [zet_zero, ← mul_assoc, hBm]
    · dsimp only [F, gCyc]
      simp only [smul_mul_assoc, mul_smul_comm]
      rw [smul_smul, smul_smul, ← _root_.mul_assoc, mul_inv_cancel₀ ha0, one_mul]
      refine congr_arg (fun M : Matrix _ _ ℂ => (a : ℂ)⁻¹ • M) ?_
      simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, mul_assoc,
        show ∀ M, B t * (B t * M) = B t * M from fun _ => by rw [← mul_assoc, hBm, if_pos rfl]]
      have hmid (j l : ZMod a) : S ^ j.val * (OM (orb t) * (P x * (B t * (S ^ l.val *
          (OM (orb t) * P x))))) = B (sh j t) * (S ^ (j + l).val * (OM (orb t) * P x)) := by
        rw [← mul_assoc (P x), ← hBP, ← mul_assoc (OM _), ← mul_assoc (OM _), hOB, mul_assoc (B t),
          ← mul_assoc (P x), ← hSPp, mul_assoc (S ^ _), ← mul_assoc (P x), ← hOMP, mul_assoc (OM _),
          hiP, ← mul_assoc (S ^ j.val), hSBp, ZMod.natCast_zmod_val, mul_assoc, ← mul_assoc (S ^ _),
          ← pow_add, pow_mod_of_eq_one hSa, ← ZMod.val_add]
      simp_rw [smul_sum]; rw [sum_comm]
      refine (sum_congr (g := fun j => B (sh j t) * ∑ m : ZMod a,
          zet a (-r * m.val) • (S ^ m.val * (OM (orb t) * P x))) rfl fun j _ => ?_).trans (by
        rw [← sum_mul, ← hsk, mul_sum]; exact sum_congr rfl fun m _ => by
          rw [mul_smul_comm, ← mul_assoc, ← hSO, mul_assoc, ← mul_assoc (OM _), hOMm
            (mem_image_of_mem _ (mem_univ t)) (mem_image_of_mem _ (mem_univ t)), if_pos rfl])
      simp_rw [smul_smul, hmid]; rw [mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft j) _ _ fun l => ?_
      rw [Equiv.coe_addLeft, mul_smul_comm, ← zet_add,
        show -r * (l.val : ℤ) + -r * j.val = -r * (j.val + l.val : ℕ) by push_cast; ring,
        zet_zmod a (-r) (j + l) _ (by simp)]
  rw [hiso r₁, hiso r₂, sub_self]
private lemma psiP_dsum (a : ℕ) [hp : Fact a.Prime] (E F : KBundle X) : kCyc a 0 (E.dsum F) -
    kCyc a 1 (E.dsum F) =
      (kCyc a 0 E - kCyc a 1 E) + (kCyc a 0 F - kCyc a 1 F) := by
  classical
  have : NeZero a := ⟨hp.1.ne_zero⟩; let G := E.dsum F
  have hcyc (r : ℤ) : cOp (α := Fin G.n) a r = gCyc a r (shMat a 1) := by
    simp only [cOp, gCyc, shiftMat_pow, mul_one, ZMod.natCast_zmod_val]
  let tag (g : Fin G.n) : Bool := (finSumFinEquiv.symm g).isRight
  let B (t : ZMod a → Bool) : Matrix (ZMod a → Fin G.n) _ ℂ :=
    diagonal fun u => if tag ∘ u = t then 1 else 0
  have hBm (t₁ t₂) : B t₁ * B t₂ = if t₁ = t₂ then B t₁ else 0 := ext fun u v => by
    by_cases huv : u = v <;> by_cases h1 : tag ∘ u = t₁ <;> by_cases h : t₁ = t₂ <;> simp_all [B]
  have hBG (t x) : B t * tpow a (G.P x) = tpow a (G.P x) * B t := ext fun u v => by
    simp only [B, diagonal_mul, mul_diagonal, tpow, of_apply]
    by_cases h : tag ∘ u = tag ∘ v; · by_cases ht : tag ∘ v = t <;> simp [h, ht]
    obtain ⟨i, hi⟩ := not_forall.mp (mt funext h)
    rw [prod_eq_zero (mem_univ i) (by
      obtain ⟨c | c, hc⟩ := finSumFinEquiv.surjective (u i) <;>
        obtain ⟨d | d, hd⟩ := finSumFinEquiv.surjective (v i) <;>
        simp only [← hc, ← hd, tag, Function.comp_apply, symm_apply_apply] at hi ⊢
      exacts [(hi rfl).elim, by simp [G, mRectSum], by simp [G, mRectSum], (hi rfl).elim])]
    simp
  have hSB (k : ZMod a) (t) : shMat a k * B t = B (fun i => t (i - k)) * shMat a k :=
    ext fun u v => by
      rw [shiftMat_mul_apply, mul_shiftMat_apply]; simp only [B, diagonal_apply]
      by_cases h : (fun i => u (i + k)) = v
      · have hu : u = fun i => v (i - k) := by rw [← h]; ext; simp
        rw [if_pos h, if_pos hu]
        exact if_congr ⟨fun e => funext fun i => by simpa [← h] using congr_fun e (i - k),
          fun e => funext fun i => by simpa [hu] using congr_fun e (i + k)⟩ rfl rfl
      · rw [if_neg h, if_neg fun e : u = _ => h (by subst e; ext; simp)]
  have hside (b : Bool) (H : KBundle X) (emb : Fin H.n → Fin G.n)
      (hinj : Function.Injective emb) (hrng : ∀ g, tag g = b ↔ ∃ c, emb c = g) (r : ℤ)
      (hblk : ∀ x i j, G.P x (emb i) (emb j) = H.P x i j) :
      kIdx (fun x => B (fun _ => b) * (cOp a r * tpow a (G.P x))) = kCyc a r H := by
    have hmem (g : ZMod a → Fin G.n) : tag ∘ g = (fun _ => b) ↔ ∃ u, emb ∘ u = g :=
      ⟨fun h => by choose u hu using fun i => (hrng (g i)).mp (congr_fun h i); exact ⟨u, funext hu⟩,
       fun ⟨u, e⟩ => e ▸ funext fun i => (hrng _).mpr ⟨u i, rfl⟩⟩
    have hBQ : B (fun _ => b) * cOp a r = cOp a r * B (fun _ => b) := by
      simp only [cOp, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul, hSB]
    have hR (x) : B (fun _ => b) * (cOp a r * tpow a (G.P x)) =
        cOp a r * tpow a (G.P x) * B (fun _ => b) := by
      rw [← mul_assoc, hBQ, mul_assoc, hBG, ← mul_assoc]
    exact kIdx_embed (f := (emb ∘ ·)) (fun _ _ e => funext fun i => hinj (congr_fun e i))
      (cMatMul continuous_const (cont_tpow a H.cont)) (cIdem a r H)
      (fun x u v => by
        simp only [B, diagonal_mul, (hmem _).mpr ⟨u, rfl⟩, ↓reduceIte, one_mul, cOp,
          Matrix.smul_mul, Matrix.sum_mul, Matrix.smul_apply, Matrix.sum_apply, shiftMat_mul_apply]
        exact congr_arg _ (sum_congr rfl fun _ _ =>
          congr_arg _ (prod_congr rfl fun _ _ => hblk ..)))
      fun x g₁ g₂ h => h.elim
        (fun h1 => by simp [B, diagonal_mul, mt (hmem g₁).mp h1])
        fun h2 => by rw [hR]; simp [B, mul_diagonal, mt (hmem g₂).mp h2]
  rw [kCyc, kCyc, orbit_cancel a (cont_tpow a G.cont) (fun x => by rw [← tpow_mul, G.idem])
    (shMat a 1) (by simp [shiftMat_pow, shiftMat_zero]) (fun x => shiftMat_tpow a 1 (G.P x))
    B hBm (ext fun u v => by by_cases h : u = v <;> simp [Matrix.sum_apply, B, one_apply, h])
    hBG (hSB 1) (fun _ => True) (fun _ _ => Iff.rfl) (cOp a 0) (cOp a 1) 0 1
    (fun _ => by simp [hcyc]) (fun _ => by simp [hcyc])]
  simp only [↓reduceIte, ← hcyc, Fintype.sum_bool]; rw [add_comm]
  have hL (g) : tag g = false ↔ ∃ c, finSumFinEquiv (.inl c) = g := by
    constructor
    · obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective g <;> simp [tag]
    · rintro ⟨c, rfl⟩; simp [tag]
  have hR (g) : tag g = true ↔ ∃ c, finSumFinEquiv (.inr c) = g := by
    constructor
    · obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective g <;> simp [tag]
    · rintro ⟨c, rfl⟩; simp [tag]
  exact congr_arg₂ (· + ·) (congr_arg₂ (· - ·) (hside false E _ (finSumFinEquiv.injective.comp
    Sum.inl_injective) hL 0
        fun _ _ _ => by simp [G, mRectSum])
      (hside false E _ (finSumFinEquiv.injective.comp Sum.inl_injective) hL 1
        fun _ _ _ => by simp [G, mRectSum]))
    (congr_arg₂ (· - ·) (hside true F _ (finSumFinEquiv.injective.comp Sum.inr_injective) hR 0
        fun _ _ _ => by simp [G, mRectSum])
      (hside true F _ (finSumFinEquiv.injective.comp Sum.inr_injective) hR 1
        fun _ _ _ => by simp [G, mRectSum]))
private def psiP (a : ℕ) [hp : Fact a.Prime] : KGrp X →+ KGrp X :=
  have : NeZero a := ⟨hp.1.ne_zero⟩; let φ (E : KBundle X) := kCyc a 0 E - kCyc a 1 E
  { toFun := Quotient.lift (fun p : KBundle X × KBundle X => φ p.1 - φ p.2) fun _ _ ⟨_, h⟩ =>
      by have h1 := congr_arg₂ (· - ·) (kCyc_iso a 0 h) (kCyc_iso a 1 h)
         simp only [psiP_dsum] at h1; dsimp only [φ]; rw [← sub_eq_zero, ← sub_eq_zero.mpr h1]; abel
    map_zero' := sub_self _
    map_add' := fun x y => Quotient.inductionOn₂ x y fun p q => by
      change φ (p.1.dsum q.1) - φ (p.2.dsum q.2) = (φ p.1 - φ p.2) + (φ q.1 - φ q.2)
      simp only [φ, psiP_dsum]; abel }
private lemma psiP_kOf (a : ℕ) [hp : Fact a.Prime] (E : KBundle X) :
    have : NeZero a := ⟨hp.1.ne_zero⟩; psiP a (kOf E) = kCyc a 0 E - kCyc a 1 E := by
  have : NeZero a := ⟨hp.1.ne_zero⟩
  have h0 (r) : kCyc a r (.triv X 0) = 0 := kIdx_zero fun _ => ext fun u => (u 0).elim0
  exact sub_eq_self.mpr (by dsimp only; rw [h0, h0, sub_self])
private lemma psiP_nat (a : ℕ) [hp : Fact a.Prime] (f : C(X, Y)) (x : KGrp Y) : psiP a (kMap f
    x) = kMap f (psiP a x) := by
  have : NeZero a := ⟨hp.1.ne_zero⟩
  exact inductionOn x fun ⟨E, F⟩ => by
    change psiP a (kMk (E.pullback f) (F.pullback f)) = kMap f (psiP a (kMk E F))
    simp only [kMk_eq_sub, map_sub, psiP_kOf, kCyc_eq]; rfl
private lemma kOf_tpow (d : ℕ) [NeZero d] (E : KBundle X) : kIdx (fun x => tpow d (E.P x)) = kOf
    E ^ d := by
  let fp (m : ℕ) (x : X) : Matrix (Fin m → Fin E.n) (Fin m → Fin E.n) ℂ :=
    of fun u v => ∏ i, E.P x (u i) (v i)
  have hcf (m) : Continuous (fp m) := continuous_matrix fun u v =>
      continuous_finsetProd univ fun i _ => cEntry E.cont (u i) (v i)
  have hif (m x) : fp m x * fp m x = fp m x := ext fun u v => by
    simp only [fp, mul_apply, of_apply, ← prod_mul_distrib]
    exact (Fintype.prod_sum fun i j => E.P x (u i) j * E.P x j (v i)).symm.trans
      (prod_congr rfl fun i _ => congr_fun (congr_fun (E.idem x) (u i)) (v i))
  have go (m : ℕ) : kIdx (fp m) = kOf E ^ m := by
    induction m with
    | zero =>
      rw [pow_zero, kIdx_eq (hcf 0) (hif 0), ← kOf_triv_one]
      let e0 : (Fin 0 → Fin E.n) ≃ Fin 1 := ⟨fun _ => 0, fun _ => Fin.elim0,
        fun _ => funext fun i => i.elim0, fun i => Subsingleton.elim _ i⟩
      exact kOf_iso (.of_perm ((Fintype.equivFin _).symm.trans e0)
        fun _ i j => by cases Subsingleton.elim i j; simp [fp])
    | succ m ih =>
      rw [pow_succ', ← ih, ← kIdx_fin E.cont E.idem, kIdx_tmul E.cont E.idem (hcf m) (hif m)]
      exact kIdx_eqv (continuous_matrix fun p q => (cEntry E.cont
        p.1 q.1).mul (cEntry (hcf m) p.2 q.2))
        (fun x => ext fun _ _ => by simp only [mul_apply, of_apply, Fintype.sum_prod_type,
          mul_mul_mul_comm, ← sum_mul_sum]; simp [← mul_apply, E.idem, hif])
        ⟨fun u => (u 0, u ∘ Fin.succ), fun p => Fin.cons p.1 p.2, fun _ => funext (Fin.cases rfl fun
          _ => rfl), fun _ => rfl⟩
        fun _ _ _ => Fin.prod_univ_succ _
  exact (kIdx_eqv (hcf d) (hif d)
    (Equiv.arrowCongr (ZMod.finEquiv d).symm.toEquiv (.refl _))
    fun _ _ _ => ((ZMod.finEquiv d).toEquiv.prod_comp _).symm).trans (go d)
private lemma psiP_rank1 (a : ℕ) [hp : Fact a.Prime] (x : KGrp X) (L : KBundle X) (hL : ∀ x
    a₁ a₂ b₁ b₂, L.P x a₁ b₁ * L.P x a₂ b₂ = L.P x a₁ b₂ * L.P x a₂ b₁) : psiP a (x * kOf L) = psiP
    a x * kOf L ^ a := by
  have : NeZero a := ⟨hp.1.ne_zero⟩
  have htm (r : ℤ) (E : KBundle X) : kCyc a r (E.tmul L) = kCyc a r E * kOf L ^ a := by
    have hiL (x) : tpow a (L.P x) * tpow a (L.P x) = tpow a (L.P x) := by rw [← tpow_mul, L.idem]
    have hcE := cMatMul (continuous_const (y := cOp a r)) (cont_tpow a E.cont)
    rw [← kOf_tpow a L, kCyc, kCyc, kIdx_tmul hcE (cIdem a r E) (cont_tpow a L.cont) hiL]
    refine kIdx_eqv (continuous_matrix fun p q =>
        (cEntry hcE p.1 q.1).mul (cEntry (cont_tpow a L.cont) p.2 q.2))
      (fun x => ext fun p q =>
        let A := cOp a r * tpow a (E.P x); let B := tpow a (L.P x)
        (Fintype.sum_prod_type _).trans <| (sum_congr rfl fun i _ =>
          (sum_congr rfl fun j _ => mul_mul_mul_comm (A p.1 i) (B p.2 j) (A i q.1) (B j q.2)).trans
            (mul_sum univ (fun j => B p.2 j * B j q.2) (A p.1 i * A i q.1)).symm).trans <|
        (sum_mul univ (fun i => A p.1 i * A i q.1) _).symm.trans <|
          show (A * A) p.1 q.1 * (B * B) p.2 q.2 = A p.1 q.1 * B p.2 q.2 by
            rw [cIdem a r E x, hiL x])
      ⟨fun u => (fun i => (finProdFinEquiv.symm (u i)).1, fun i => (finProdFinEquiv.symm (u i)).2),
       fun p i => finProdFinEquiv (p.1 i, p.2 i),
       fun _ => funext fun _ => finProdFinEquiv.apply_symm_apply _, fun _ => by ext <;> simp⟩
      fun x u v => ?_
    simp only [of_apply, cOp, smul_mul_assoc, sum_mul, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, shiftMat_mul_apply, _root_.mul_assoc, tpow, tmul, matRectKron,
      prod_mul_distrib]
    exact congr_arg ((a : ℂ)⁻¹ * ·) (sum_congr rfl fun k _ => congr_arg (_ * ·)
      (congr_arg (_ * ·) <| by
        have hp (g : Equiv.Perm (ZMod a)) : ∀ w : ZMod a → Fin L.n, ∏ i,
            L.P x (w (g i)) (finProdFinEquiv.symm (v i)).2 =
              ∏ i, L.P x (w i) (finProdFinEquiv.symm (v i)).2 :=
          Equiv.Perm.swap_induction_on g (fun _ => rfl) fun _ p q hpq ih w =>
            (ih (w ∘ Equiv.swap p q)).trans <| by
              classical
              rw [← prod_sdiff (subset_univ {p, q}), ← prod_sdiff (s₁ := {p, q}) (subset_univ _),
                prod_pair hpq, prod_pair hpq]
              exact congr_arg₂ _ (prod_congr rfl fun c hc => by
                simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hc
                rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hc.2.1 hc.2.2])
                (by simp [mul_comm, hL x])
        exact hp (Equiv.addRight k) fun i => (finProdFinEquiv.symm (u i)).2))
  exact inductionOn x fun ⟨E, F⟩ => by
    change psiP a (kMk E F * kOf L) = psiP a (kMk E F) * kOf L ^ a
    simp only [kMk_eq_sub, sub_mul, ← kOf_tmul, map_sub, psiP_kOf, htm]
private lemma psiP_of_rank1 (a : ℕ) [hp : Fact a.Prime] (L : KBundle X) (hL : ∀ x a₁ a₂ b₁ b₂,
    L.P x a₁ b₁ * L.P x a₂ b₂ = L.P x a₁ b₂ * L.P x a₂ b₁) : psiP a (kOf L) = kOf L ^ a := by
  have : NeZero a := ⟨hp.1.ne_zero⟩
  have hsh (k : ZMod a) : shMat (α := Fin 1) a k = 1 := ext fun x y => by
    cases Subsingleton.elim x y
    simp [shMat, one_apply, Subsingleton.elim (fun i => x (i + k)) x]
  have h1 : psiP a (1 : KGrp X) = 1 := (psiP_kOf a (.triv X 1)).trans <| by
    rw [kCyc, show (fun x : X => cOp a 0 * tpow a ((triv X 1).P x)) =
        fun x => tpow a ((triv X 1).P x) from funext fun _ => by
          simp [cOp, hsh, zet_zero, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀
            ((Nat.cast_ne_zero (R := ℂ)).mpr hp.1.ne_zero)], kOf_tpow, kOf_triv_one, one_pow,
      kCyc, kIdx_zero fun _ => by
        simp only [cOp, hsh, ← sum_smul, zet_geom, if_neg fun h : (a : ℤ) ∣ -1 => by
          have := Int.le_of_dvd one_pos (dvd_neg.mp h); have := hp.1.two_le; omega, zero_smul,
          smul_zero, zero_mul], sub_zero]
  simpa only [h1, one_mul] using psiP_rank1 a 1 L hL
private def psi2 : KGrp X →+ KGrp X :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; psiP 2
private def psi3 : KGrp X →+ KGrp X :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; psiP 3
private lemma psi2_sub_sq (x : KGrp X) : ∃ y : KGrp X, psi2 x - x * x = 2 • y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsq (E : KBundle X) : kOf E * kOf E = kCyc 2 0 E + kCyc 2 1 E := by
    have ho := kIdx_orth_sum univ (fun r : ZMod 2 => fun x => cOp 2 r.val * tpow 2 (E.P x))
      (fun _ _ => cMatMul continuous_const (cont_tpow 2 E.cont))
      (fun r _ => cIdem 2 r.val E) fun r₁ _ r₂ _ h x => by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc (cOp 2 _), ← cycOp_tpow, ← Matrix.mul_assoc
          (cOp 2 _), cOp_mul, if_neg fun ⟨_, _⟩ => h ((ZMod.val_injective 2) (by
            have := r₁.val_lt; have := r₂.val_lt; omega)), zero_mul, zero_mul]
    simp only [← sum_mul, cOp_sum, one_mul] at ho; rw [← sq, ← kOf_tpow 2 E, ho]
    exact (Fintype.sum_equiv (ZMod.finEquiv 2).toEquiv _ (fun i : Fin 2 => kCyc 2 i.val E)
      fun r => by fin_cases r <;> rfl).trans (Fin.sum_univ_two _)
  exact inductionOn x fun ⟨E, F⟩ =>
    ⟨kOf E * kOf F - kOf F * kOf F - kCyc 2 1 E + kCyc 2 1 F, by
      change psi2 (kMk E F) - kMk E F * kMk E F = _
      simp only [kMk_eq_sub, map_sub, psi2, psiP_kOf, sub_mul, mul_sub, mul_comm (kOf F), two_smul,
        hsq]; abel⟩
private lemma kCyc_zmod (d : ℕ) [NeZero d] {r₁ r₂ : ℤ} (h : (d : ℤ) ∣ r₁ - r₂) (E : KBundle X) :
    kCyc d r₁ E = kCyc d r₂ E :=
  congr_arg (fun C => kIdx fun x => C * tpow d (E.P x)) <| congr_arg ((d : ℂ)⁻¹ • ·) <|
    sum_congr rfl fun j _ => congr_arg (· • _) <| zet_congr d <| by
      rw [show -r₁ * (j.val : ℤ) - -r₂ * j.val = -(r₁ - r₂) * j.val by ring]
      exact (dvd_neg.mpr h).mul_right _
private lemma kCyc_neg (d : ℕ) [NeZero d] (r : ℤ) (E : KBundle X) : kCyc d (-r) E = kCyc d r E :=
  kIdx_eqv (cMatMul continuous_const (cont_tpow d E.cont)) (cIdem d r E)
    (Equiv.arrowCongr (.neg (ZMod d)) (.refl _)) fun x u v => by
      simp only [cOp, smul_mul_assoc, sum_mul, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        shiftMat_mul_apply]
      exact congr_arg ((d : ℂ)⁻¹ * ·) (Fintype.sum_equiv (.neg (ZMod d)) _ _ fun j =>
        congr_arg₂ (· * ·) ((congr_arg (zet d) (by ring : - -r * (j.val : ℤ) = -r * -j.val)).trans
          (zet_zmod d (-r) (-j) (-j.val) (by simp)))
          (Fintype.prod_equiv (.neg (ZMod d)) _ _ fun i =>
            congr_arg₂ (E.P x) (congr_arg u (by simp; ring)) (congr_arg v (by simp))))
private lemma kCyc_crt (a b : ℕ) [hp : Fact a.Prime] [hb : Fact b.Prime] (hab : a ≠ b)
    (ua ub : ℕ) (hua : ((a * ua : ℕ) : ZMod b) = 1) (hub : ((b * ub : ℕ) : ZMod a) = 1) (m : ℤ)
    (c : ZMod b) (hc : (b : ℤ) ∣ m * ua - a * c.val) (E : KBundle X) :
    have : NeZero (a * b) := ⟨mul_ne_zero hp.1.ne_zero hb.1.ne_zero⟩
    have : NeZero a := ⟨hp.1.ne_zero⟩; have : NeZero b := ⟨hb.1.ne_zero⟩
    kCyc (a * b) m E - kCyc (a * b) (m + b) E =
      kCyc a (m * ub) (cycBdl b c.val E) - kCyc a ((m + b) * ub) (cycBdl b c.val E) := by
  classical
  have : NeZero a := ⟨hp.1.ne_zero⟩; have : NeZero b := ⟨hb.1.ne_zero⟩
  have : NeZero (a * b) := ⟨mul_ne_zero hp.1.ne_zero hb.1.ne_zero⟩
  let ep : ZMod a × ZMod b ≃+* ZMod (a * b) :=
    (ZMod.chineseRemainder ((Nat.coprime_primes hp.1 hb.1).mpr hab)).symm
  let ea := ep (1, 0); let eb := ep (0, 1); let ι := ZMod (a * b) → Fin E.n
  have hea : ea = (b * ub : ℕ) := ep.symm.injective <| by
    rw [ep.symm_apply_apply, map_natCast]; exact Prod.ext (by exact_mod_cast hub.symm) (by simp)
  have heb : eb = (a * ua : ℕ) := ep.symm.injective <| by
    rw [ep.symm_apply_apply, map_natCast]; exact Prod.ext (by simp) (by exact_mod_cast hua.symm)
  have hea0 : (a : ZMod (a * b)) * ea = 0 := by
    dsimp only [ea]; rw [← map_natCast ep, ← map_mul, show ((a : ZMod a × ZMod b) * (1, 0)) = 0
      from Prod.ext (by simp) (by simp), map_zero]
  have hepa (p s) (n : ℕ) : ep (p, s) + n * ea = ep (p + n, s) := by
    dsimp only [ea]; rw [← map_natCast ep, ← map_mul, ← map_add]; congr 1; ext <;> simp
  have hepb (p s) : ep (p, s) + eb = ep (p, s + 1) := by rw [← map_add]; simp
  let uf (u : ι) (p : ZMod a) (s : ZMod b) := u (ep (p, s))
  let eqv : ι ≃ (ZMod a → ZMod b → Fin E.n) :=
    (Equiv.arrowCongr ep.toEquiv (.refl _)).symm.trans (Equiv.curry ..)
  let pMat (M : ZMod a → Matrix (ZMod b → Fin E.n) _ ℂ) : Matrix ι ι ℂ :=
    of fun u v => ∏ p, M p (uf u p) (uf v p)
  have pMul (M N) : pMat M * pMat N = pMat fun p => M p * N p := ext fun _ _ => by
    simp only [pMat, mul_apply, of_apply, Fintype.prod_sum, ← prod_mul_distrib]
    exact Fintype.sum_equiv eqv _ _ fun _ => rfl
  have htp (x) : tpow (a * b) (E.P x) = pMat fun _ => tpow b (E.P x) := ext fun _ _ => by
    simp only [pMat, tpow, of_apply, ← prod_product', univ_product_univ]
    exact (ep.toEquiv.prod_comp _).symm
  let B (t : ZMod a → ZMod b) : Matrix ι ι ℂ := pMat fun p => cOp b (t p).val
  have hBm (t₁ t₂) : B t₁ * B t₂ = if t₁ = t₂ then B t₁ else 0 := by
    rw [pMul]; split_ifs with ht; · subst ht; simp [B, cOp_mul]
    obtain ⟨p, hp'⟩ := not_forall.mp (mt funext ht)
    refine ext fun _ _ => prod_eq_zero (mem_univ p) ?_
    change (cOp (α := Fin E.n) b (t₁ p).val * cOp (α := Fin E.n) b (t₂ p).val) _ _ = 0
    rw [cOp_mul, if_neg fun ⟨k, _⟩ => hp' <| (ZMod.val_injective b) <| by
      have := (t₁ p).val_lt; have := (t₂ p).val_lt
      rcases lt_trichotomy k 0 with _ | rfl | _ <;> nlinarith]; rfl
  have hBs : ∑ t, B t = 1 := ext fun u v => by
    simp only [Matrix.sum_apply, B, pMat, of_apply, one_apply,
      ← Fintype.prod_sum fun p (k : ZMod b) => cOp b k.val (uf u p) (uf v p),
      show ∀ p, (∑ k : ZMod b, cOp b k.val (uf u p) (uf v p)) = if uf u p = uf v p then 1 else 0
        from fun p => by
          simpa [Matrix.sum_apply, one_apply] using
            congr_fun (congr_fun (cOp_sum b) (uf u p)) (uf v p)]
    by_cases h : u = v; · subst h; simp
    obtain ⟨p, hp'⟩ := not_forall.mp (mt (fun e => eqv.injective (funext e)) h)
    exact (prod_eq_zero (mem_univ p) (if_neg hp')).trans (if_neg h).symm
  let S : Matrix ι ι ℂ := shMat (a * b) ea
  have hBE (t x) : B t * tpow (a * b) (E.P x) = tpow (a * b) (E.P x) * B t := by
    simp [B, htp, pMul, cycOp_tpow]
  have hSB (t) : S * B t = B (fun i => t (i - 1)) * S := ext fun u v => by
    rw [shiftMat_mul_apply, mul_shiftMat_apply]
    exact Fintype.prod_equiv (Equiv.addRight 1) _ _ fun p => by
      have ha (s) : ep (p, s) + ea = ep (p + 1, s) := by simpa using hepa p s 1
      simpa using congr_arg₂ (cOp b (t p).val) (funext fun s => congr_arg u (ha s))
        (funext fun s => congr_arg v (eq_sub_of_add_eq (ha s)))
  have hpb (t) (k : ℕ) : shMat (a * b) (k * eb) * B t =
      zet b ((∑ p, ((t p).val : ℤ)) * k) • B t := Nat.rec (by simp [shiftMat_zero, zet_zero])
    (fun k ih => by
      have h1 : shMat (a * b) eb * B t = zet b (∑ p, ((t p).val : ℤ)) • B t := ext fun u v => by
        rw [shiftMat_mul_apply]; simp only [B, pMat, of_apply, Matrix.smul_apply, smul_eq_mul]
        have ht (p) : cOp b (t p).val (uf (fun l => u (l + eb)) p) (uf v p) =
            zet b (t p).val * cOp b (t p).val (uf u p) (uf v p) := by
          have hs := congr_fun (congr_fun (shiftMat_cycOp (α := Fin E.n) b 1 (t p).val) (uf u p))
            (uf v p)
          rw [shiftMat_mul_apply, ← zet_zmod b _ 1 1 (by simp), mul_one] at hs
          exact (congr_fun (congr_arg _ (funext fun s => congr_arg u (hepb p s))) _).trans hs
        simp_rw [ht, prod_mul_distrib]
        exact congr_arg (· * _) (by simp [zet, ← Complex.exp_sum, mul_sum, sum_div])
      rw [← shiftMat_pow, pow_succ, mul_assoc, h1, mul_smul_comm, shiftMat_pow, ih, smul_smul,
        ← zet_add]; congr 2; push_cast; ring) k
  have hred (n : ℤ) (t) : cOp (a * b) n * B t =
      if (b : ℤ) ∣ n * ua - ∑ p, ((t p).val : ℤ) then gCyc a (n * ub) S * B t else 0 := by
    set s : ℤ := ∑ p, ((t p).val : ℤ)
    have hin (j : ZMod a) : (∑ k : ZMod b, zet (a * b) (-n * (ep (j, k)).val) •
        (shMat (a * b) (ep (j, k)) * B t)) = (∑ k : ZMod b, zet b ((s - n * ua) * k.val)) •
          (zet a (-(n * ub) * j.val) • (S ^ j.val * B t)) := by
      rw [sum_smul]; refine sum_congr rfl fun k _ => ?_
      have he : ep (j, k) = (j.val : ZMod (a * b)) * ea + k.val * eb := by
        rw [show (j, k) = j.val • (1, 0) + k.val • (0, 1) by ext <;> simp, map_add, map_nsmul,
          map_nsmul]; simp [ea, eb]
      rw [← zet_zmod (a * b) (-n) _ ((j.val * (b * ub) + k.val * (a * ua) : ℕ) : ℤ)
          (by rw [he, hea, heb]; push_cast; ring),
        show -n * ((j.val * (b * ub) + k.val * (a * ua) : ℕ) : ℤ) =
          b * (-(n * ub) * j.val) + a * (-(n * ua) * k.val) by push_cast; ring, zet_add,
        show zet (a * b) (b * (-(n * ub) * j.val)) = zet a (-(n * ub) * j.val) by
          rw [mul_comm a b, zet_mul_left b a], zet_mul_left a b, he, ← shiftMat_add,
        mul_assoc, hpb, ← shiftMat_pow, mul_smul_comm, smul_smul, smul_smul, mul_right_comm,
        _root_.mul_assoc, ← zet_add,
        show s * (k.val : ℤ) + -(n * ua) * k.val = (s - n * ua) * k.val by ring, mul_comm (zet a _)]
    have hdvd : (b : ℤ) ∣ s - n * ua ↔ (b : ℤ) ∣ n * ua - s := by rw [← dvd_neg, neg_sub]
    dsimp only [cOp]; rw [smul_mul_assoc, Finset.sum_mul, ← ep.toEquiv.sum_comp,
      Fintype.sum_prod_type]
    refine (congr_arg (((a * b : ℕ) : ℂ)⁻¹ • ·) (sum_congr rfl fun j _ =>
      (sum_congr rfl fun k _ => smul_mul_assoc ..).trans (hin j))).trans ?_
    rw [← smul_sum, zet_geom b, if_congr hdvd rfl rfl]; split_ifs
    · dsimp only [gCyc]; rw [smul_mul_assoc, Finset.sum_mul, smul_smul]
      simp_rw [smul_mul_assoc]; congr 1
      rw [Nat.cast_mul, mul_inv, _root_.mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hb.1.ne_zero), mul_one]
    · simp
  change kIdx _ - kIdx _ = kIdx _ - kIdx _
  rw [orbit_cancel a (cont_tpow _ E.cont) (fun x => by rw [← tpow_mul, E.idem]) S
      (by simp [S, shiftMat_pow, hea0, shiftMat_zero]) (fun x => shiftMat_tpow _ ea (E.P x)) B hBm
      hBs hBE hSB (fun t => (b : ℤ) ∣ m * ua - ∑ p, ((t p).val : ℤ))
      (fun t k => by dsimp only; rw [← (Equiv.subRight k).sum_comp fun p => ((t p).val : ℤ)]; rfl)
      _ _ (m * ub) ((m + b) * ub) (hred m) (fun t => (hred (m + b) t).trans (if_congr
        (by rw [add_mul, add_sub_right_comm]; exact dvd_add_left (dvd_mul_right _ _)) rfl rfl)),
    sum_eq_single c (fun c' _ hne => if_neg fun hd => hne <| sub_eq_zero.mp <| by
      have h1 : (b : ℤ) ∣ a * (c'.val - c.val) := by
        simpa [ZMod.card, sub_sub_sub_cancel_left, ← mul_sub] using dvd_sub hc hd
      simpa [← _root_.mul_assoc, show (ua : ZMod b) * a = 1 by rw [mul_comm, ← Nat.cast_mul, hua]]
        using congr_arg ((ua : ZMod b) * ·) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h1))
      (by simp), if_pos (by simpa [ZMod.card] using hc)]
  have hcst (r : ℤ) : kIdx (fun x => B (fun _ => c) * (gCyc a r S * tpow (a * b) (E.P x))) =
      kCyc a r (cycBdl b c.val E) := by
    have hBR : B (fun _ => c) * gCyc a r S = gCyc a r S * B (fun _ => c) := by
      have hn (n : ℕ) : S ^ n * B (fun _ => c) = B (fun _ => c) * S ^ n := Nat.rec (by simp)
        (fun n ih => by rw [pow_succ', mul_assoc, ih, ← mul_assoc, hSB, mul_assoc, ← pow_succ']) n
      dsimp only [gCyc]; rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
      simp_rw [mul_smul_comm, smul_mul_assoc, hn]
    exact kIdx_eqv (cMatMul continuous_const (cont_tpow a (cycBdl b c.val E).cont))
      (cIdem a r _) (eqv.trans (.arrowCongr (.refl _) (equivFin _))) fun x u v => by
        rw [← mul_assoc, hBR, mul_assoc]; dsimp only [gCyc, cOp]
        rw [smul_mul_assoc, smul_mul_assoc, Finset.sum_mul, Finset.sum_mul]
        simp_rw [smul_mul_assoc]; simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        exact congr_arg ((a : ℂ)⁻¹ * ·) (sum_congr rfl fun j _ =>
          congr_arg (zet a (-r * j.val) * ·) (by
        rw [shiftMat_pow (a * b) ea j.val]
        rw [shiftMat_mul_apply, shiftMat_mul_apply, htp]; dsimp only [B]; rw [pMul]
        exact prod_congr rfl fun p _ => congr_arg₂ _
          ((funext fun s => congr_arg u (by simpa using hepa p s j.val)).trans
            (symm_apply_apply _ _).symm) (symm_apply_apply _ _).symm))
  exact congr_arg₂ (· - ·) (hcst _) (hcst _)
private lemma psi23_comm (x : KGrp X) : psi2 (psi3 x) = psi3 (psi2 x) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hb (E : KBundle X) : psi2 (psi3 (kOf E)) = psi3 (psi2 (kOf E)) := by
    have h1 := kCyc_crt 2 3 (by omega) 2 1 rfl rfl 0 0 ⟨0, by simp [ZMod.val_zero]⟩ E
    have h2 := kCyc_crt 2 3 (by omega) 2 1 rfl rfl 4 1 ⟨2, by rw [ZMod.val_one]; norm_num⟩ E
    have h3 := kCyc_crt 3 2 (by omega) 1 2 rfl rfl 0 0 ⟨0, by simp [ZMod.val_zero]⟩ E
    have h4 := kCyc_crt 3 2 (by omega) 1 2 rfl rfl 3 1 ⟨0, by rw [ZMod.val_one]; norm_num⟩ E
    simp only [ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul,
      zero_add, show ∀ r, kCyc (3 * 2) r E = kCyc (2 * 3) r E from fun _ => rfl] at h1 h2 h3 h4
    rw [kCyc_zmod 2 (r₁ := 3 * 1) (r₂ := 1) ⟨1, by norm_num⟩] at h1
    rw [kCyc_zmod 2 (r₁ := 4 * 1) (r₂ := 0) ⟨2, by norm_num⟩,
      kCyc_zmod 2 (r₁ := (4 + 3) * 1) (r₂ := 1) ⟨3, by norm_num⟩,
      kCyc_zmod (2 * 3) (r₁ := 4 + 3) (r₂ := 1) ⟨1, by norm_num⟩,
      kCyc_zmod (2 * 3) (r₁ := 4) (r₂ := -2) ⟨1, by norm_num⟩, kCyc_neg] at h2
    rw [kCyc_zmod 3 (r₁ := 2 * 2) (r₂ := 1) ⟨1, by norm_num⟩] at h3
    rw [kCyc_zmod 3 (r₁ := 3 * 2) (r₂ := 0) ⟨2, by norm_num⟩,
      kCyc_zmod 3 (r₁ := (3 + 2) * 2) (r₂ := 1) ⟨3, by norm_num⟩,
      kCyc_zmod (2 * 3) (r₁ := 3 + 2) (r₂ := -1) ⟨1, by norm_num⟩, kCyc_neg] at h4
    simp only [psi2, psi3, psiP_kOf, map_sub, kCyc_eq]; simp only [← kCyc_eq]
    rw [← h1, ← h2, ← h3, ← h4]; abel
  exact inductionOn x fun ⟨E, F⟩ => by
    change psi2 (psi3 (kMk E F)) = psi3 (psi2 (kMk E F)); simp only [kMk_eq_sub, map_sub, hb]

end

/-! ## Section 3: Relative Products, Complex Bott Periodicity, and Smash Exactness -/

noncomputable section
open Quotient (ind inductionOn inductionOn₂ sound)
open Matrix Finset Set Filter Metric MeasureTheory
open KBundle (triv dsum tmul)
open scoped unitInterval Matrix.Norms.Operator
open Equiv (symm_apply_apply apply_symm_apply)
open Real (sqrt sq_sqrt sqrt_pos sqrt_nonneg sqrt_sq two_pi_pos sin cos norm_eq_abs
  norm_of_nonneg)

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private lemma kMap_col_inj {A : Set Z} (r : C(Z, Z)) (hrA : ∀ z, r z ∈ A)
    (hrid : ∀ a ∈ A, r a = a) {y : KGrp (ColPt Z A)} (hy : y ∈ KRed (ColPt Z A)
    (cBase Z A)) (h0 : kMap (cMap Z A) y = 0) : y = 0 := by
  let q := cMap Z A; let pt := cBase Z A
  obtain ⟨E₀, r₀, rfl⟩ := kGroup_eq_kOf_sub_triv y
  obtain ⟨k, hk⟩ := kOf_eq_iff.mp (sub_eq_zero.mp (by rwa [map_sub] at h0))
  let E := E₀.dsum (.triv _ k)
  obtain ⟨al, bt, hal, hbt, pal, pbt, hba, hab⟩ := hk.trans (idemIso_triv_add Z r₀ k)
  let a : Z → CMat (r₀ + k) E.n := al; let b : Z → CMat E.n (r₀ + k) := bt
  have h1 (z) : E.P (q z) * b z = b z := idem_left_absorb (E.idem (q z)) (pbt z)
  have h2 (z) : a z * E.P (q z) = a z := idem_right_absorb (E.idem (q z)) (pal z)
  have h3 (z) : a z * b z = 1 := hab z; have h4 (z) : b z * a z = E.P (q z) := hba z
  have hp (z) : E.P (q (r z)) = E.P pt := congr_arg E.P (cMap_in (hrA z))
  let fA := cLift ⟨fun z => b (r z) * a z, cMatMul (hbt.comp r.2) hal⟩ (E.P pt)
    fun x hx => by change b (r x) * a x = E.P pt; rw [hrid x hx, h4, cMap_in hx]
  let fB := cLift ⟨fun z => b z * a (r z), cMatMul hbt (hal.comp r.2)⟩ (E.P pt)
    fun x hx => by change b x * a (r x) = E.P pt; rw [hrid x hx, h4, cMap_in hx]
  have hiso : KIso E (E.pullback (.const _ pt)) := ⟨fA, fB, fA.2, fB.2,
    ind (Sum.rec (fun z => by
      change b (r z) * a z = E.P pt * (b (r z) * a z) * E.P (q z)
      rw [← hp z, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2])
      fun _ => by change E.P pt = E.P pt * E.P pt * E.P pt; simp [E.idem pt]),
    ind (Sum.rec (fun z => by
      change b z * a (r z) = E.P (q z) * (b z * a (r z)) * E.P pt
      rw [← hp z, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2])
      fun _ => by change E.P pt = E.P pt * E.P pt * E.P pt; simp [E.idem pt]),
    ind (Sum.rec (fun z => by
      change b z * a (r z) * (b (r z) * a z) = E.P (q z)
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (a _), h3, Matrix.one_mul, h4]) fun _ => E.idem pt),
    ind (Sum.rec (fun z => by
      change b (r z) * a z * (b z * a (r z)) = E.P pt
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (a z), h3, Matrix.one_mul, h4, hp])
      fun _ => E.idem pt)⟩
  have heq : kOf E₀ - kOf (.triv _ r₀) = kOf E - kOf (.triv _ (r₀ + k)) := by
    simp only [E, kOf_dsum, ← kOf_triv_add]; abel
  refine heq.trans ((show kOf E - kOf (.triv _ (r₀ + k)) =
      kMap (.const _ pt) (kOf E₀ - kOf (.triv _ r₀)) by
    rw [heq, map_sub, kMap_kOf, kMap_kOf, kOf_iso hiso]).trans
    (kMap_const0 _ (fun _ => rfl) hy))

/-! ### Circle Integration, Laurent Density, and Atiyah--Bott Linearization -/

private abbrev S1 : Type := sphere (0 : ℂ) 1
private instance : CompactSpace S1 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
private def eCircle (t : ℝ) : ℂ := Complex.exp (.I * t)
private lemma norm_eCircle (t : ℝ) : ‖eCircle t‖ = 1 := by simp [eCircle, mul_comm Complex.I]
private lemma eCircle_ne_zero (t : ℝ) : eCircle t ≠ 0 := by simp [eCircle]
private def s1Of (t : ℝ) : S1 := ⟨eCircle t, by simp [norm_eCircle]⟩
private lemma continuous_eCircle : Continuous eCircle := by unfold eCircle; fun_prop
private lemma s1_ne_zero (z : S1) : z.1 ≠ 0 :=
  fun e => by simpa [e] using mem_sphere_zero_iff_norm.mp z.2
private lemma s1_conj_mul (z : S1) : starRingEnd ℂ z.1 * z.1 = 1 := by
  simp [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp z.2]
private def circleAvg (f : ℝ → ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, f t
private lemma circleAvg_const (c : ℂ) : circleAvg (fun _ => c) = c := by
  simp [circleAvg]; field_simp [Real.pi_ne_zero]
private lemma circleAvg_const_mul (c : ℂ) (f : ℝ → ℂ) : circleAvg (fun t => c * f t) = c * circleAvg
    f := by
  simp [circleAvg, intervalIntegral.integral_const_mul, mul_left_comm]
private lemma circleAvg_mul_const (f : ℝ → ℂ) (c : ℂ) : circleAvg (fun t => f t * c) = circleAvg f *
    c := by
  simp [circleAvg, intervalIntegral.integral_mul_const, mul_assoc]
private lemma circleAvg_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) : circleAvg (fun t
    => f t + g t) = circleAvg f + circleAvg g := by
  rw [circleAvg, intervalIntegral.integral_add (hf.intervalIntegrable ..)
    (hg.intervalIntegrable ..), mul_add]; rfl
private lemma circleAvg_sub {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) : circleAvg (fun t
    => f t - g t) = circleAvg f - circleAvg g := by
  rw [circleAvg, intervalIntegral.integral_sub (hf.intervalIntegrable ..)
    (hg.intervalIntegrable ..), mul_sub]; rfl
private lemma circleAvg_sum {ι : Type} (s : Finset ι) {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, Continuous (f
    i)) : circleAvg (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, circleAvg (f i) := by
  rw [circleAvg, intervalIntegral.integral_finsetSum fun i hi => (hf i hi).intervalIntegrable ..,
    mul_sum]; rfl
private lemma circleAvg_eq_circleIntegral (f : ℂ → ℂ) {r : ℝ} (hr : 0 < r) : circleAvg (fun t => f
    (r * eCircle t)) =
      (2 * (Real.pi : ℂ) * .I)⁻¹ * ∮ z in C(0, r), z⁻¹ * f z := by
  have heq (t : ℝ) : deriv (circleMap 0 r) t • ((circleMap 0 r t)⁻¹ * f (circleMap 0 r t)) =
      .I * f (r * eCircle t) := by
    rw [deriv_circleMap, show circleMap 0 r t = r * eCircle t by simp [circleMap, eCircle,
      mul_comm], smul_eq_mul]
    linear_combination .I * f (r * eCircle t) * mul_inv_cancel₀ (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr hr.ne') (eCircle_ne_zero t))
  simp only [circleIntegral, heq, intervalIntegral.integral_const_mul, circleAvg]
  push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
private lemma circleAvg_eCircle_zpow (n : ℤ) : circleAvg (fun t => eCircle t ^ n) = if n = 0 then 1
    else 0 := by
  by_cases hn : n = 0; · simp [hn, circleAvg_const]
  rw [if_neg hn, show (fun t => eCircle t ^ n) = fun t => ((1 : ℝ) * eCircle t) ^ n by simp,
    circleAvg_eq_circleIntegral (· ^ n) one_pos, circleIntegral.integral_congr zero_le_one
      (g := fun z => (z - 0) ^ (n - 1)) fun z hz => by
        dsimp only; rw [sub_zero, zpow_sub_one₀ (by rintro rfl; simp at hz), mul_comm],
    circleIntegral.integral_sub_zpow_of_ne (by omega), mul_zero]
private lemma circleAvg_geom_out {w : ℂ} {r : ℝ} (hw : ‖w‖ < r) : circleAvg (fun t => (r : ℂ) *
    eCircle t / ((r : ℂ) * eCircle t - w)) = 1 := by
  have hr : 0 < r := (norm_nonneg w).trans_lt hw
  rw [circleAvg_eq_circleIntegral (fun z => z / (z - w)) hr, circleIntegral.integral_congr hr.le
    (g := fun z => (z - w)⁻¹ • (1 : ℂ)) fun z hz => by
      dsimp only; rw [div_eq_mul_inv, inv_mul_cancel_left₀ (by rintro rfl; simp [hr.ne] at hz),
        smul_eq_mul, mul_one]]
  exact (differentiableOn_const (1 : ℂ)).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
    (by simpa)
private lemma circleAvg_geom_in {w : ℂ} (hw : 1 < ‖w‖) : circleAvg (fun t => eCircle t / (w -
    eCircle t)) = 0 := by
  have hne {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : w - z ≠ 0 := fun e => by
    linarith [mem_closedBall_zero_iff.mp hz, congr_arg norm (sub_eq_zero.mp e)]
  rw [show (fun t => eCircle t / (w - eCircle t)) = fun t => ((1 : ℝ) * eCircle t) /
      (w - (1 : ℝ) * eCircle t) by simp, circleAvg_eq_circleIntegral (fun z => z / (w - z)) one_pos,
    circleIntegral.integral_congr zero_le_one (g := fun z => (w - z)⁻¹) fun z hz => by
      dsimp only; rw [div_eq_mul_inv, inv_mul_cancel_left₀ (by rintro rfl; simp at hz)],
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable (f := fun z => (w - z)⁻¹)
      zero_le_one countable_empty ((continuousOn_const.sub continuousOn_id).inv₀ fun _ => hne)
      fun _ hz =>
      (differentiableAt_id.const_sub w).inv (hne (ball_subset_closedBall hz.1)), mul_zero]
private def matAvg {N : ℕ} (F : ℝ → SqMat N) : SqMat N := fun i j => circleAvg fun t => F t i j
private lemma matAvg_add {N : ℕ} {F G : ℝ → SqMat N} (hF : Continuous F) (hG : Continuous G) :
    matAvg (fun t => F t + G t) = matAvg F + matAvg G :=
  ext fun _ _ => circleAvg_add (by fun_prop) (by fun_prop)
private lemma matAvg_const_mul {N : ℕ} (C : SqMat N) {F : ℝ → SqMat N} (hF : Continuous F) : matAvg
    (fun t => C * F t) = C * matAvg F := ext fun _ _ => by
  simp only [matAvg, mul_apply]; rw [circleAvg_sum _ fun _ _ => by fun_prop]
  simp [circleAvg_const_mul]
private lemma matAvg_mul_const {N : ℕ} {F : ℝ → SqMat N} (hF : Continuous F) (C : SqMat N) : matAvg
    (fun t => F t * C) = matAvg F * C := ext fun _ _ => by
  simp only [matAvg, mul_apply]; rw [circleAvg_sum _ fun _ _ => by fun_prop]
  simp [circleAvg_mul_const]
private def pEval {m : ℕ} (d : ℕ) (c : Fin (d + 1) → SqMat m) (z : ℂ) : SqMat m := ∑ j, z ^ j.1 •
    c j
private lemma laurent_approx {m : ℕ} [CompactSpace Y] [T2Space Y] {G : Y × S1 → SqMat m} (hG :
    Continuous G) {ε : ℝ} (hε : 0 < ε) : ∃ (M : ℕ) (c : Fin (2 * M + 1) → Y → SqMat m), 2 ≤ M ∧
      (∀ j, Continuous (c j)) ∧
      ∀ y (z : S1), matL1 (z.1 ^ M • G (y, z) - pEval (2 * M) (fun j => c j y) z.1) < ε := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨2, fun _ _ => 0, le_rfl, fun _ => continuous_const, fun _ _ => by simp [matL1, hε]⟩
  let zf : C(Y × S1, ℂ) := ⟨fun q => q.2.1, continuous_subtype_val.comp continuous_snd⟩
  let gen : Set C(Y × S1, ℂ) := {zf} ∪ range fun g : C(Y, ℂ) => g.comp pFst
  let A := StarAlgebra.adjoin ℂ gen
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A
    fun p q hpq => if hz : p.2 ≠ q.2 then
      ⟨zf, ⟨zf, StarAlgebra.subset_adjoin ℂ gen (.inl rfl), rfl⟩, Subtype.val_injective.ne hz⟩
    else by
      obtain ⟨r, hr0, hr1, _⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x :=
        p.1)) (isClosed_singleton (x := q.1)) (disjoint_singleton.mpr fun e => hpq (Prod.ext e
        (not_not.mp hz)))
      exact
      ⟨_, ⟨_, StarAlgebra.subset_adjoin ℂ gen (.inr ⟨⟨fun y => r y, by fun_prop⟩, rfl⟩), rfl⟩,
        show (r p.1 : ℂ) ≠ r q.1 by simp [hr0 rfl, hr1 rfl]⟩
  have hLA {f} (hf : f ∈ A) : ∃ (S : Finset ℤ) (a : ℤ → C(Y, ℂ)),
      ∀ y (z : S1), f (y, z) = ∑ k ∈ S, a k y * z.1 ^ k := by
    induction hf using StarAlgebra.adjoin_induction with
    | mem _ hx => rcases hx with rfl | ⟨g, rfl⟩
                  exacts [⟨{1}, fun _ => 1, fun _ _ => by simp [zf]⟩,
                          ⟨{0}, fun _ => g, fun _ _ => by simp [pFst]⟩]
    | algebraMap c => exact ⟨{0}, fun _ => .const Y c, fun _ _ => by simp⟩
    | add _ _ _ _ i1 i2 =>
      rcases i1 with ⟨S₁, a₁, e₁⟩; rcases i2 with ⟨S₂, a₂, e₂⟩
      exact ⟨S₁ ∪ S₂, fun k => (if k ∈ S₁ then a₁ k else 0) + if k ∈ S₂ then a₂ k else 0,
        fun y z => by simp only [e₁, e₂, ContinuousMap.coe_add, Pi.add_apply, add_mul,
          sum_add_distrib]; congr 1 <;> simp [apply_ite (fun g : C(Y, ℂ) => g y), sum_ite_mem]⟩
    | mul _ _ _ _ i1 i2 =>
      rcases i1 with ⟨S₁, a₁, e₁⟩; rcases i2 with ⟨S₂, a₂, e₂⟩
      refine ⟨(S₁ ×ˢ S₂).image fun p => p.1 + p.2, fun k => ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p => p.1 +
        p.2 = k), a₁ p.1 * a₂ p.2, fun y z => ?_⟩
      simp only [e₁, e₂, mul_sum, sum_mul, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.coe_mul, Pi.mul_apply]
      rw [sum_comm, ← sum_product', ← sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ => p.1 + p.2) fun
        _ => mem_image_of_mem _]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun p hp => by
        have hp' : p.1 + p.2 = _ := (mem_filter.mp hp).2; rw [← hp', zpow_add₀ (s1_ne_zero z)]; ring
    | star _ _ ih =>
      rcases ih with ⟨S, a, e⟩; exact ⟨S.image Neg.neg, fun k => star (a (-k)), fun y z => by
        change starRingEnd ℂ _ = _; rw [e, map_sum, sum_image neg_injective.injOn]
        exact sum_congr rfl fun _ _ => by simp [eq_inv_of_mul_eq_one_left (s1_conj_mul z)]⟩
  let η : ℝ := ε / (m * m : ℕ)
  have h1 (i j : Fin m) : ∃ (S : Finset ℤ) (a : ℤ → C(Y, ℂ)),
      ∀ y (z : S1), ‖G (y, z) i j - ∑ k ∈ S, a k y * z.1 ^ k‖ < η := by
    obtain ⟨f, hfA, hfg⟩ := mem_closure_iff.mp
      (show (⟨(G · i j), cEntry hG i j⟩ : C(Y × S1, ℂ)) ∈ A.topologicalClosure by
        rw [htop]; trivial) η
      (by positivity)
    obtain ⟨S, a, e⟩ := hLA hfA; exact ⟨S, a, fun y z => by
      simpa [e, dist_eq_norm] using (ContinuousMap.dist_apply_le_dist (y, z)).trans_lt hfg⟩
  choose S a ha using h1
  let M := 2 + ∑ i, ∑ j, ∑ k ∈ S i j, k.natAbs
  let c (l : Fin (2 * M + 1)) (y : Y) : SqMat m :=
    of fun i j => if (l.1 : ℤ) - M ∈ S i j then a i j (l.1 - M) y else 0
  refine ⟨M, c, by omega, fun _ => continuous_matrix fun i j => by
    dsimp [c]; split_ifs; exacts [(a i j _).2, continuous_const], fun y z => ?_⟩
  have he (i j) : (z.1 ^ M • G (y, z) - pEval (2 * M) (fun l => c l y) z.1) i j =
      z.1 ^ M * (G (y, z) i j - ∑ k ∈ S i j, a i j k y * z.1 ^ k) := by
    have hbd {k : ℤ} (hk : k ∈ S i j) : k.natAbs < M :=
      (single_le_sum (f := Int.natAbs) (fun _ _ => Nat.zero_le _) hk).trans_lt (by
        dsimp only [M]; linarith [single_le_sum (fun b _ => Nat.zero_le (∑ k ∈ S i b, k.natAbs))
          (mem_univ j), single_le_sum (fun a _ => Nat.zero_le (∑ b, ∑ k ∈ S a b, k.natAbs))
          (mem_univ i)])
    simp only [pEval, c, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, of_apply,
      smul_eq_mul, mul_sub, mul_sum, mul_ite, mul_zero, ← sum_filter]
    refine congr_arg (_ - ·) (sum_nbij'
      (fun k : ℤ => (⟨min (2 * M) (k + M).toNat, by omega⟩ : Fin (2 * M + 1)))
      (fun l => (l.1 : ℤ) - M)
      (fun k hk => mem_filter.mpr ⟨mem_univ _, by
        have := hbd hk; rwa [show ((min (2 * M) (k + M).toNat : ℕ) : ℤ) - M = k by omega]⟩)
      (fun _ hl => (mem_filter.mp hl).2) (fun k hk => by have := hbd hk; dsimp; omega)
      (fun _ _ => Fin.ext (by dsimp; omega)) fun k hk => by
        have := hbd hk; dsimp only; rw [min_eq_right (by omega),
          show (((k + M).toNat : ℕ) : ℤ) - M = k by omega,
          show z.1 ^ (k + M).toNat = z.1 ^ M * z.1 ^ k by
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (s1_ne_zero z)]; congr 1; omega]
        ring).symm
  have ne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
  exact (sum_lt_sum_of_nonempty ne fun i _ => sum_lt_sum_of_nonempty ne fun j _ => by
    simpa [he, mem_sphere_zero_iff_norm.mp z.2] using ha i j y z).trans_eq
    (by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, η]
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hm0])
private lemma isUnit_of_mul1 {N : ℕ} {A B : SqMat N} (h : A * B = 1) :
    IsUnit A := (isUnit_iff_isUnit_det A).mpr <| isUnit_iff_ne_zero.mpr fun h0 =>
  zero_ne_one' ℂ (by simpa [det_mul, h0] using congr_arg det h)
private lemma mul_inv_unit {N : ℕ} {A : SqMat N} (h : IsUnit A) : A * A⁻¹ = 1 :=
    mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp h)
private lemma inv_mul_unit {N : ℕ} {A : SqMat N} (h : IsUnit A) : A⁻¹ * A = 1 :=
    nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp h)
private lemma inv_eq_right_inv {N : ℕ} {A B : SqMat N} (h : A * B = 1) : A⁻¹ = B := by
  rw [← mul_one A⁻¹, ← h, ← mul_assoc, inv_mul_unit (isUnit_of_mul1 h), one_mul]
private lemma cMatInv {N : ℕ} {M : Y → SqMat N} (hM : Continuous M) (hu : ∀ y, IsUnit
    (M y)) : Continuous fun y => (M y)⁻¹ := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (hM.matrix_det.inv₀ fun y => ((isUnit_iff_isUnit_det _).mp (hu y)).ne_zero).smul
    (continuous_matrix fun _ _ => by simp only [adjugate_apply, det_apply]; fun_prop)
private def cProj {N : ℕ} (A B : SqMat N) : SqMat N := matAvg fun t => (eCircle t • A + B)⁻¹ *
    (eCircle t • A)
private def cauchyProjL {N : ℕ} (A B : SqMat N) : SqMat N := matAvg fun t => eCircle t • A *
    (eCircle t • A + B)⁻¹
private lemma cauchyProj_intertwine {N : ℕ} {A B : SqMat N} (hu : ∀ z : S1, IsUnit (z.1 • A + B)) :
    A * cProj A B = cauchyProjL A B * A ∧ B * cProj A B = cauchyProjL A B * B := by
  have hA0 : Continuous fun t => eCircle t • A := continuous_eCircle.smul continuous_const
  have hi := cMatInv (hA0.add continuous_const) fun t => hu (s1Of t)
  refine ⟨(matAvg_const_mul A (F := fun t => (eCircle t • A + B)⁻¹ * (eCircle t • A))
      (cMatMul hi hA0)).symm.trans ((congr_arg matAvg (funext fun _ => by
        simp [mul_assoc])).trans
        (matAvg_mul_const (F := fun t => eCircle t • A * (eCircle t • A + B)⁻¹)
          (cMatMul hA0 hi) A)),
    (matAvg_const_mul B (F := fun t => (eCircle t • A + B)⁻¹ * (eCircle t • A))
      (cMatMul hi hA0)).symm.trans ((congr_arg matAvg (funext fun t => by
        set M := eCircle t • A + B
        calc B * (M⁻¹ * (eCircle t • A)) = (M - eCircle t • A) * M⁻¹ * (eCircle t • A) := by
              simp [M, mul_assoc]
          _ = eCircle t • A * (M⁻¹ * (M - eCircle t • A)) := by
              have hu' : IsUnit M := hu (s1Of t)
              rw [sub_mul, mul_inv_unit hu', sub_mul, one_mul, mul_sub, inv_mul_unit hu',
                mul_sub, mul_one, mul_assoc]
          _ = eCircle t • A * M⁻¹ * B := by simp [M, mul_assoc])).trans
        (matAvg_mul_const (F := fun t => eCircle t • A * (eCircle t • A + B)⁻¹)
          (cMatMul hA0 hi) B))⟩
private lemma cauchyProj_idem {N : ℕ} {A B : SqMat N} (hu : ∀ z : S1, IsUnit (z.1 • A + B)) :
    cProj A B * cProj A B = cProj A B := by
  obtain ⟨δ₀, hδ₀, hsub⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open
    (isOpen_compl_singleton.preimage (by simp only [det_apply]; fun_prop :
      Continuous fun z : ℂ => (z • A + B).det))
    fun z hz => ((isUnit_iff_isUnit_det _).mp (hu ⟨z, hz⟩)).ne_zero
  let δ := min (1 / 2) δ₀; have hδ : 0 < δ := lt_min (by norm_num) hδ₀
  have hann {w : ℂ} (hw : |‖w‖ - 1| < δ) : IsUnit (w • A + B) := by
    have hw0 : w ≠ 0 := by rintro rfl; simp [δ] at hw; linarith
    refine (isUnit_iff_isUnit_det _).mpr (Ne.isUnit (hsub (mem_thickening_iff.mpr
      ⟨w / ‖w‖, by simp [hw0], ?_⟩)))
    have hn : (‖w‖ : ℂ) ≠ 0 := by simp [hw0]
    rw [dist_eq_norm, show w - w / ‖w‖ = ((‖w‖ - 1 : ℝ) : ℂ) * (w / ‖w‖) by
      field_simp [hn]; push_cast; ring1, norm_mul, Complex.norm_real, norm_eq_abs, norm_div,
      Complex.norm_real, norm_of_nonneg (norm_nonneg w), div_self (norm_ne_zero_iff.mpr hw0),
      mul_one]; exact hw.trans_le (min_le_right ..)
  let g (z : ℂ) := (z • A + B)⁻¹ * (z • A)
  have hgd {z : ℂ} (hz : |‖z‖ - 1| < δ) (i j) : DifferentiableAt ℂ (g · i j) z := by
    have hd : Differentiable ℂ fun w : ℂ => (w • A + B).det := by simp only [det_apply]; fun_prop
    have hadj (a b) : Differentiable ℂ fun w : ℂ => (w • A + B).adjugate a b := by
      simp only [adjugate_apply, det_apply]
      exact .fun_sum fun p _ => .const_smul (.fun_finsetProd fun k _ => by
        by_cases h : p k = b <;> simp only [updateRow_apply, h, ↓reduceIte] <;> fun_prop) _
    rw [show (g · i j) = fun w => ∑ k, ((w • A + B).det)⁻¹ * (w • A + B).adjugate i k * (w * A k j)
      from funext fun _ => by
        simp only [g, Matrix.inv_def, Ring.inverse_eq_inv', smul_mul_assoc, mul_smul_comm,
          Matrix.smul_apply, mul_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun _ _ => by ring]
    exact .fun_sum fun k _ => (((hd z).inv
      ((isUnit_iff_isUnit_det _).mp (hann hz)).ne_zero).mul (hadj i k z)).mul
      (differentiableAt_id.mul_const _)
  let r : ℝ := 1 + δ / 2; have hr1 : 1 < r := by dsimp [r]; linarith
  have hrδ : |‖(r : ℂ)‖ - 1| < δ := by
    rw [Complex.norm_of_nonneg (by dsimp [r]; linarith), show r - 1 = δ / 2 by ring,
      abs_of_pos (half_pos hδ)]
    linarith
  have hsh : cProj A B = matAvg fun t => g (r * eCircle t) := ext fun i j => by
    have hm {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r \ ball 0 1) : |‖z‖ - 1| < δ := by
      simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hz
      rw [abs_of_nonneg (by linarith)]; dsimp [r] at hz; linarith
    have h1 := circleAvg_eq_circleIntegral (g · i j) one_pos
    have hc :=
      Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable (c :=
        0) (f := (g · i j)) one_pos hr1.le countable_empty (fun _ hz => (hgd (hm hz) i
        j).continuousAt.continuousWithinAt) fun _ hz =>
        hgd (hm ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩) i j
    simp only [Complex.ofReal_one, one_mul, sub_zero, smul_eq_mul] at h1 hc
    exact h1.trans (hc ▸ (circleAvg_eq_circleIntegral (g · i j) (by linarith)).symm)
  have hdne (t s : ℝ) : (r : ℂ) * eCircle s - eCircle t ≠ 0 := fun e => by
    have := congr_arg norm (sub_eq_zero.mp e)
    simp [norm_eCircle, abs_of_pos (by linarith : 0 < r)] at this; linarith
  have halg (t s : ℝ) : g (eCircle t) * g (r * eCircle s) =
      ((r : ℂ) * eCircle s / (r * eCircle s - eCircle t)) • g (eCircle t) -
      (eCircle t / (r * eCircle s - eCircle t)) • g (r * eCircle s) := by
    set z := eCircle t; set w := (r : ℂ) * eCircle s
    have hres : (z • A + B)⁻¹ - (w • A + B)⁻¹ = (w - z) • ((z • A + B)⁻¹ * A * (w • A + B)⁻¹) := by
      rw [mul_assoc, ← mul_smul_comm, ← smul_mul_assoc,
        show (w - z) • A = w • A + B - (z • A + B) by rw [sub_smul]; abel, sub_mul, mul_sub,
        mul_inv_unit (hann (by simpa [w, norm_eCircle] using hrδ)), mul_one, ← mul_assoc,
        inv_mul_unit (show IsUnit (eCircle t • A + B) from hu (s1Of t)), one_mul]
    calc g z * g w = (z * (w - z)⁻¹) • (((z • A + B)⁻¹ - (w • A + B)⁻¹) * (w • A)) := by
          simp only [g, hres, mul_smul_comm, smul_mul_assoc, mul_assoc, smul_smul]
          exact congr_arg (· • _) (by rw [← mul_div_cancel_right₀ (w * z) (hdne t s)]; ring)
      _ = _ := by
          simp only [g, sub_mul, smul_sub, mul_smul_comm, smul_smul, div_eq_mul_inv]
          exact congr_arg₂ _ (congr_arg (· • _) (by ring)) (congr_arg (· • _) (by ring))
  have hec := continuous_eCircle
  have h1c : Continuous fun t => g (eCircle t) :=
    cMatMul (cMatInv (by fun_prop) fun t => hu (s1Of t)) (by fun_prop)
  have hrc : Continuous fun s => g (r * eCircle s) := cMatMul
    (cMatInv (by fun_prop) fun _ => hann (by simpa [norm_eCircle] using hrδ))
    (by fun_prop)
  conv_lhs => arg 2; rw [hsh]
  refine ext fun i j => ?_
  have hl : (cProj A B * matAvg fun s => g (r * eCircle s)) i j =
      circleAvg fun t => circleAvg fun s => (g (eCircle t) * g (r * eCircle s)) i j := by
    simp only [cProj, matAvg, mul_apply, ← circleAvg_mul_const]
    refine (circleAvg_sum (f := fun k t => g (eCircle t) i k * circleAvg fun s => g (r * eCircle s)
      k j) _ fun k _ => (cEntry h1c i k).mul
        continuous_const).symm.trans (congr_arg circleAvg (funext fun t => ?_))
    simp_rw [← circleAvg_const_mul]
    exact (circleAvg_sum _ fun k _ => continuous_const.mul (cEntry hrc k j)).symm
  rw [hl]; simp_rw [halg, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  let H₂ (p : ℝ × ℝ) := eCircle p.1 / (r * eCircle p.2 - eCircle p.1) * g (r * eCircle p.2) i j
  have c2 : Continuous H₂ := (Continuous.div (by fun_prop) (by fun_prop) fun p => hdne p.1 p.2).mul
    ((cEntry hrc i j).comp continuous_snd)
  rw [congr_arg circleAvg (funext fun t => (circleAvg_sub
        (f := fun s => (r : ℂ) * eCircle s / ((r : ℂ) * eCircle s - eCircle t) * g (eCircle t) i j)
        (g := fun s => H₂ (t, s))
        ((Continuous.div (by fun_prop) (by fun_prop) (hdne t)).mul continuous_const)
        (by fun_prop)).trans (by
          rw [circleAvg_mul_const, circleAvg_geom_out (by simp [norm_eCircle, hr1]), one_mul])),
    circleAvg_sub (f := fun t => g (eCircle t) i j) (g := fun t => circleAvg fun s => H₂ (t, s))
      (cEntry h1c i j) (continuous_const.mul <|
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun t s => H₂
        (t, s)) c2 0 (2 * Real.pi)), (show (circleAvg fun t => circleAvg fun s => H₂ (t, s)) =
          circleAvg fun s => circleAvg fun t => H₂ (t, s) by
        simp_rw [circleAvg, intervalIntegral.integral_const_mul, ← _root_.mul_assoc,
          intervalIntegral.integral_of_le two_pi_pos.le]
        refine congr_arg (_ * ·) (integral_integral_swap ?_)
        have hi : IntegrableOn H₂ (Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi)) volume :=
          (c2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
        rwa [IntegrableOn, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
          ← Measure.prod_restrict] at hi),
    congr_arg circleAvg (funext fun s => (circleAvg_mul_const
      (fun t => eCircle t / ((r : ℂ) * eCircle s - eCircle t)) (g (r * eCircle s) i j)).trans (by
      rw [circleAvg_geom_in (by simp [norm_eCircle, abs_of_pos (by linarith : 0 < r), hr1]),
        zero_mul])), circleAvg_const, sub_zero]; rfl
private abbrev cauchyBundle {N : ℕ} (A B : Y → SqMat N) (hA : Continuous A) (hB : Continuous B) (hu
    : ∀ y (z : S1), IsUnit (z.1 • A y + B y)) : KBundle Y :=
  ⟨N, fun y => cProj (A y) (B y), continuous_matrix fun i j =>
    have h1 := (continuous_eCircle.comp continuous_snd).smul (hA.comp continuous_fst)
    have hF := cMatMul (cMatInv (h1.add (hB.comp continuous_fst))
      fun p => hu p.1 (s1Of p.2)) h1
    continuous_const.mul <| intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y t => ((eCircle t • A y + B y)⁻¹ * (eCircle t • A y)) i j)
      (cEntry hF i j) 0 (2 * Real.pi),
    fun y => cauchyProj_idem (hu y)⟩
private lemma linear_factor_homotopy {N : ℕ} {A B : Y → SqMat N} (hA : Continuous A) (hB :
    Continuous B) (hu : ∀ y (z : S1), IsUnit (z.1 • A y + B y)) :
    let Q (y) := cProj (A y) (B y); let C (y) := A y * Q y + B y * (1 - Q y)
    ∃ H : (Y × I) × S1 → SqMat N, Continuous H ∧ (∀ p, IsUnit (H p)) ∧ (∀ y, IsUnit (C y)) ∧ (∀ y z,
      H ((y, 0), z) = z.1 • A y + B y) ∧
      ∀ y z, H ((y, 1), z) = C y * (z.1 • Q y + (1 - Q y)) := by
  intro Q C; have hQc : Continuous Q := (cauchyBundle A B hA hB hu).cont
  have hQ2 (y) : Q y * Q y = Q y := cauchyProj_idem (hu y)
  have hmul (y) (X₁ X₂ Y₁ Y₂ : SqMat N) :
      (X₁ * Q y + X₂ * (1 - Q y)) * (Q y * Y₁ + (1 - Q y) * Y₂) =
        X₁ * Q y * Y₁ + X₂ * (1 - Q y) * Y₂ := by
    have h1 : Q y * (1 - Q y) = 0 := by simp [mul_sub, hQ2 y]
    simp only [mul_add, add_mul, mul_assoc]; simp [← mul_assoc (Q y), ← mul_assoc (1 - Q y),
      hQ2 y, h1, show (1 - Q y) * Q y = 0 by simp [sub_mul, hQ2 y],
      show (1 - Q y) * (1 - Q y) = 1 - Q y by simp [sub_mul, h1]]
  let H (p : (Y × I) × S1) := let u : ℂ := ((1 - p.1.2.1 : ℝ) : ℂ)
    (p.2.1 • A p.1.1 + u • B p.1.1) * Q p.1.1 + ((u * p.2.1) • A p.1.1 + B p.1.1) * (1 - Q p.1.1)
  have hH0 (y) (z : S1) : H ((y, 0), z) = z.1 • A y + B y := by simp [H, ← mul_add]
  have hH1 (y) (z : S1) : H ((y, 1), z) = C y * (z.1 • Q y + (1 - Q y)) := by
    simpa [H, C, mul_smul_comm, smul_mul_assoc] using (hmul y (A y) (B y) (z.1 • 1) 1).symm
  have hHu (p) : IsUnit (H p) := by
    rcases p with ⟨⟨y, s⟩, z⟩
    by_cases hs : s = 0; · exact hs ▸ hH0 y z ▸ hu y z
    set u : ℝ := 1 - s; have hu0 : 0 ≤ u := sub_nonneg.mpr s.2.2
    have hu1 : u < 1 := sub_lt_self 1 (s.2.1.lt_of_ne' fun e => hs (Subtype.ext e))
    have hzn := mem_sphere_zero_iff_norm.mp z.2; have hec := continuous_eCircle
    have hi := cMatInv ((hec.smul continuous_const).add continuous_const)
      fun t => hu y (s1Of t)
    have hne {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : v - u * w ≠ 0 := fun e => by
      have := congr_arg norm (sub_eq_zero.mp e); simp [hv, hw, abs_of_nonneg hu0] at this; linarith
    have hd1 (t) := hne hzn (norm_eCircle t); have hd2 (t) := hne (norm_eCircle t) hzn
    let P := cauchyProjL (A y) (B y); let gL (t) := eCircle t • A y * (eCircle t • A y + B y)⁻¹
    have hgL : Continuous gL := cMatMul (hec.smul continuous_const) hi
    let Rm := matAvg fun t => (eCircle t / (z.1 - u * eCircle t)) • (eCircle t • A y + B y)⁻¹
    let Rp := matAvg fun t => (eCircle t / (eCircle t - u * z.1)) • (eCircle t • A y + B y)⁻¹
    have hRm : (z.1 • A y + (u : ℂ) • B y) * Rm = P := by
      let k (t) := (u : ℂ) * eCircle t / (z.1 - u * eCircle t)
      have halg (t) : (eCircle t / (z.1 - u * eCircle t)) • (z.1 • A y + (u : ℂ) • B y) =
          eCircle t • A y + k t • (eCircle t • A y + B y) := ext fun _ _ =>
        mul_right_cancel₀ (hd1 t) <| by
          simp only [k, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul]
          simp only [mul_comm _ (z.1 - _), ← _root_.mul_assoc, mul_div_cancel₀ _ (hd1 t)]; ring1
      rw [← matAvg_const_mul _ (F := fun t => (eCircle t / (z.1 - u * eCircle t)) •
          (eCircle t • A y + B y)⁻¹) ((hec.div (by fun_prop) hd1).smul hi),
        congr_arg matAvg (funext fun t => show _ = gL t + k t • 1 by
          have hu' : IsUnit (eCircle t • A y + B y) := hu y (s1Of t)
          rw [mul_smul_comm, ← smul_mul_assoc, halg, add_mul, smul_mul_assoc (k t),
            mul_inv_unit hu']), matAvg_add (F := gL) (G := fun t => k t • 1) hgL
          ((Continuous.div (by fun_prop) (by fun_prop) hd1).smul continuous_const),
        show matAvg (fun t => k t • (1 : Matrix (Fin N) _ ℂ)) = 0 from ext fun _ _ => by
          rcases hu0.eq_or_lt with h0 | hup; · simp [k, ← h0, matAvg, circleAvg_const]
          have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hup.ne'
          simp only [matAvg, Matrix.smul_apply, smul_eq_mul, circleAvg_mul_const, k,
            Matrix.zero_apply]
          rw [show (fun t => (u : ℂ) * eCircle t / (z.1 - u * eCircle t)) =
              fun t => eCircle t / (z.1 / u - eCircle t) from funext fun _ => by field_simp [huc],
            circleAvg_geom_in (by rw [norm_div, hzn, Complex.norm_of_nonneg hu0]
                                  exact (one_lt_div hup).mpr hu1),
            zero_mul], add_zero]; rfl
    have hRp : (((u : ℂ) * z.1) • A y + B y) * Rp = 1 - P := by
      let k (t) := ((1 : ℝ) : ℂ) * eCircle t / ((1 : ℝ) * eCircle t - u * z.1) - 1
      have halg (t) : (eCircle t / (eCircle t - u * z.1)) • (((u : ℂ) * z.1) • A y + B y) =
          (1 + k t) • (eCircle t • A y + B y) - eCircle t • A y := ext fun _ _ => by
        simp only [k, Complex.ofReal_one, one_mul, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul]
        field_simp [hd2 t]; ring
      rw [← matAvg_const_mul _ (F := fun t => (eCircle t / (eCircle t - u * z.1)) •
          (eCircle t • A y + B y)⁻¹) ((hec.div (by fun_prop) hd2).smul hi),
        congr_arg matAvg (funext fun t => show _ = 1 - gL t + k t • 1 by
          rw [mul_smul_comm, ← smul_mul_assoc, halg, sub_mul, add_smul, one_smul, add_mul,
            smul_mul_assoc, show (eCircle t • A y + B y) * _ = 1 from
              mul_inv_unit (hu y (s1Of t))]; dsimp [gL]; abel),
        matAvg_add (F := fun t => 1 - gL t) (G := fun t => k t • 1) (continuous_const.sub hgL)
          ((((continuous_const.mul hec).div ((continuous_const.mul hec).sub continuous_const)
            fun t => by simpa using hd2 t).sub
            continuous_const).smul continuous_const),
        show matAvg (fun t => k t • (1 : Matrix (Fin N) _ ℂ)) = 0 from ext fun _ _ => by
          simp only [matAvg, Matrix.smul_apply, smul_eq_mul, circleAvg_mul_const, k,
            Matrix.zero_apply]
          rw [circleAvg_sub (f := fun t => ((1 : ℝ) : ℂ) * eCircle t / (((1 : ℝ) : ℂ) * eCircle t -
              u * z.1)) (g := fun _ => 1)
              (Continuous.div (by fun_prop) (by fun_prop) fun t => by simpa using hd2 t)
              continuous_const,
            circleAvg_geom_out (by simp [hzn, abs_of_nonneg hu0, hu1]), circleAvg_const, sub_self,
            zero_mul], add_zero,
        show matAvg (fun t => 1 - gL t) = 1 - P from ext fun i j =>
          (circleAvg_sub continuous_const (cEntry hgL i j)).trans
            (by rw [circleAvg_const]; rfl)]
    have ⟨hAQ, hBQ⟩ := cauchyProj_intertwine (hu y)
    have hP2 : P * P = P := by
      have he : (cProj (A y)ᵀ (B y)ᵀ)ᵀ = P := ext fun _ _ => congr_arg circleAvg <|
        funext fun t => by
          change ((eCircle t • (A y)ᵀ + (B y)ᵀ)⁻¹ * (eCircle t • (A y)ᵀ))ᵀ _ _ = _
          rw [← transpose_smul, ← transpose_add, ← transpose_nonsing_inv, ← transpose_mul]; rfl
      simpa [← he] using congr_arg transpose (cauchyProj_idem fun w => (isUnit_iff_isUnit_det _).mpr
        (by simpa [← transpose_smul, ← transpose_add] using (isUnit_iff_isUnit_det _).mp (hu y w)))
    have itw (α β : ℂ) : (α • A y + β • B y) * Q y = P * (α • A y + β • B y) := by
      simp [Q, P, add_mul, mul_add, hAQ, hBQ]
    refine isUnit_of_mul1 (B := Q y * (Rm * P) + (1 - Q y) * (Rp * (1 - P))) ?_
    dsimp only [H]; rw [show ((1 - s.1 : ℝ) : ℂ) = u by simp [u], hmul, itw,
      show (((u : ℂ) * z.1) • A y + B y) * (1 - Q y) = (1 - P) * (((u : ℂ) * z.1) • A y + B y) by
        have h := itw (u * z.1) 1; simp only [one_smul] at h
        simp [mul_sub, sub_mul, h]]
    rw [mul_assoc P, ← mul_assoc _ Rm, hRm, mul_assoc (1 - P), ← mul_assoc _ Rp, hRp]
    simp [mul_sub, sub_mul, hP2]
  refine ⟨H, by dsimp [H]; fun_prop, hHu, fun y => ?_, hH0, hH1⟩
  have h1 := hH1 y (s1Of 0) ▸ hHu ((y, 1), s1Of 0); simpa [s1Of, eCircle] using h1
private def blkMat {d m : ℕ} (F : Fin d → Fin d → SqMat m) : SqMat (d * m) := fun i j =>
  F (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm i).2
    (finProdFinEquiv.symm j).2
private lemma blkMat_mul {d m : ℕ} (F G : Fin d → Fin d → SqMat m) : blkMat F * blkMat G = blkMat
    fun r s => ∑ k, F r k * G k s := ext fun _ _ => by
  simp only [blkMat, mul_apply, Matrix.sum_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    symm_apply_apply]
private lemma blkMat_one (d m : ℕ) : blkMat (fun r s : Fin d => if r = s then (1 : SqMat m) else 0)
    = 1 :=
  ext fun i j => by
    obtain ⟨⟨r₁, a₁⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨r₂, a₂⟩, rfl⟩ := finProdFinEquiv.surjective j
    by_cases h1 : r₁ = r₂ <;> by_cases h2 : a₁ = a₂ <;> simp [blkMat, one_apply, h1, h2]
private lemma blkDiag_mul {d m : ℕ} (D₁ D₂ : Fin d → SqMat m) : (blkMat fun r s => if r = s then D₁
    r else 0) * (blkMat fun r s => if r = s then D₂ r else 0) =
      blkMat fun r s => if r = s then D₁ r * D₂ r else 0 := by
  rw [blkMat_mul]; congr 1; funext r s
  rw [sum_eq_single r (fun _ _ h => by simp [h.symm]) (by simp)]; split_ifs <;> simp_all
private lemma cont_blkMat {d m : ℕ} {F : Y → Fin d → Fin d → SqMat m} (hF : ∀ r s, Continuous
    fun y => F y r s) : Continuous fun y => blkMat (F y) :=
  continuous_matrix fun _ _ => cEntry (hF _ _) _ _
private def linA {d m : ℕ} (c : Fin (d + 1) → SqMat m) : SqMat (d * m) := blkMat fun r s =>
  if r.1 + 1 < d then (if s = r then -1 else 0) else if s.1 + 1 = d then c (.last d) else 0
private def linB {d m : ℕ} (c : Fin (d + 1) → SqMat m) : SqMat (d * m) := blkMat fun r s =>
  if r.1 + 1 < d then (if s.1 = r.1 + 1 then 1 else 0) else c s.castSucc
private lemma continuous_linAB {d m : ℕ} {c : Fin (d + 1) → Y → SqMat m} (hc : ∀ j, Continuous (c
    j)) : Continuous (fun y => linA fun j => c j y) ∧ Continuous (fun y => linB fun j => c j y) :=
  ⟨cont_blkMat fun _ _ => by dsimp [linA]; split_ifs <;> first | exact hc _ | fun_prop,
   cont_blkMat fun _ _ => by dsimp [linB]; split_ifs <;> first | exact hc _ | fun_prop⟩
private def linV (d m : ℕ) (z : ℂ) (t : ℝ) : SqMat (d * m) :=
  blkMat fun r s => if s.1 = r.1 then 1 else if s.1 < r.1 then ((t : ℂ) * z) ^ (r.1 - s.1) • 1
    else 0
private def linQ {d m : ℕ} (c : Fin (d + 1) → SqMat m) (z : ℂ) (s : Fin d) : SqMat m :=
  ∑ k : Fin d, if s.1 ≤ k.1 then
    z ^ (k.1 - s.1) • (c k.castSucc + if k.1 + 1 = d then z • c (.last d) else 0) else 0
private def linW {d m : ℕ} (c : Fin (d + 1) → SqMat m) (z : ℂ) (t : ℝ) : SqMat (d * m) := blkMat fun
    r s =>
  if r = s then 1 else if h : r.1 + 1 = d ∧ s.1 + 1 < d then -(t : ℂ) • linQ c z ⟨s.1 + 1, h.2⟩
    else 0
private def linSi (d m : ℕ) : SqMat (d * m) :=
  blkMat fun r s => if r.1 = 0 then (if s.1 + 1 = d then 1 else 0) else if r.1 = s.1 + 1 then 1
    else 0
private lemma lin_elim {d m : ℕ} (hd : 1 ≤ d) (c : Fin (d + 1) → SqMat m) (z : ℂ) (t : ℝ) : IsUnit
    (linV d m z t) ∧ IsUnit (linW c z t) ∧ IsUnit (linSi d m) ∧
      (t = 1 → linSi d m * (linW c z t * (z • linA c + linB c) * linV d m z t) =
        blkMat fun r s => if r = s then (if r.1 = 0 then pEval d c z else 1) else 0) := by
  have shMul (D : SqMat m) : linSi d m * blkMat (fun a s : Fin d =>
      if a.1 + 1 < d then (if s.1 = a.1 + 1 then 1 else 0) else if s.1 = 0 then D else 0) =
      blkMat fun r s => if r = s then (if r.1 = 0 then D else 1) else 0 := by
    dsimp only [linSi]; rw [blkMat_mul]; congr 1; funext r s; by_cases hr : r.1 = 0
    · rw [sum_eq_single ⟨d - 1, by omega⟩ (fun k _ hk => by
        have : k.1 + 1 < d := by have := Fin.val_ne_of_ne hk; dsimp at this; omega
        simp [hr, this, this.ne]) (by simp)]
      have hs0 : r = s ↔ s.1 = 0 := by rw [Fin.ext_iff, hr, eq_comm]
      by_cases e : s.1 = 0 <;> simp [hr, show d - 1 + 1 = d by omega, hs0, e]
    · rw [sum_eq_single ⟨r.1 - 1, by omega⟩ (fun k _ hk => by
        have hne : k.1 + 1 ≠ r.1 := fun e => hk (Fin.ext (by dsimp; omega))
        simp [hr, hne.symm])
        (by simp)]
      by_cases e : r = s
      · subst e; simp [hr, show r.1 - 1 + 1 = r.1 by omega, r.2]
      · have hne : s.1 ≠ r.1 := fun h => e (Fin.ext h.symm)
        simp [show r.1 - 1 + 1 = r.1 by omega, r.2, e, hne]
  let tz : ℂ := t * z
  refine ⟨isUnit_of_mul1 (B := blkMat fun r s =>
      if s.1 = r.1 then 1 else if r.1 = s.1 + 1 then (-tz) • 1 else 0) <| by
      dsimp only [linV]; rw [blkMat_mul, ← blkMat_one]; congr 1; funext r s; by_cases hrs : r = s
      · subst hrs; rw [sum_eq_single r (fun k _ hk => by
          have := Fin.val_ne_of_ne hk; split_ifs <;> first | omega | simp) (by simp)]; simp
      · simp only [hrs, ↓reduceIte]; by_cases hlt : s.1 < r.1
        · let k1 : Fin d := ⟨s.1 + 1, by omega⟩
          rw [← sum_subset (subset_univ {s, k1}) fun k _ hk => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              have h1 : k.1 ≠ s.1 + 1 := fun e => hk.2 (Fin.ext e)
              simp [(Fin.val_ne_of_ne hk.1).symm, h1],
            sum_pair (Fin.ne_of_val_ne (by dsimp [k1]; omega))]
          by_cases he : r.1 = s.1 + 1; · simp [tz, k1, he]
          simp [tz, k1, hlt, smul_smul, show s.1 ≠ r.1 by omega, show s.1 + 1 ≠ r.1 by omega,
            show s.1 + 1 < r.1 by omega, show r.1 - s.1 = r.1 - (s.1 + 1) + 1 by omega, pow_succ']
        · exact sum_eq_zero fun _ _ => by split_ifs <;> first | omega | simp,
    isUnit_of_mul1 (B := blkMat fun r s => if r = s then 1
      else if h : r.1 + 1 = d ∧ s.1 + 1 < d then (t : ℂ) • linQ c z ⟨s.1 + 1, h.2⟩ else 0) <| by
      dsimp only [linW]; rw [blkMat_mul, ← blkMat_one]; congr 1; funext r s
      by_cases hr : r.1 + 1 = d ∧ r ≠ s
      · rw [← sum_subset (subset_univ {r, s}) fun k _ hk => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            have h1 : k.1 + 1 ≠ d := fun e => hk.1 (Fin.ext (by omega))
            simp [hk.2, Ne.symm hk.1, h1],
          sum_pair hr.2]; have := Fin.val_ne_of_ne hr.2; simp [hr, show s.1 + 1 < d by omega]
      · rw [sum_eq_single r (fun k _ hk => by
          by_cases e : r.1 + 1 = d
          · obtain rfl : r = s := not_not.mp fun hs => hr ⟨e, hs⟩
            have h1 : k.1 + 1 ≠ d := fun ek => hk (Fin.ext (by omega))
            simp [hk, hk.symm, h1]
          · simp [hk.symm, e]) (by simp)]; by_cases e : r = s <;> simp_all,
    isUnit_of_mul1 (by simpa [blkMat_one] using shMul 1), fun ht => ?_⟩
  subst ht
  have hLV : (z • linA c + linB c) * linV d m z 1 =
      blkMat fun r s => if r.1 + 1 < d then (if s.1 = r.1 + 1 then 1 else 0) else linQ c z s := by
    dsimp only [linV]; rw [show z • linA c + linB c = blkMat fun r s : Fin d =>
      z • (if r.1 + 1 < d then (if s = r then -1 else 0) else if s.1 + 1 = d then c (.last d) else
        0) + if r.1 + 1 < d then (if s.1 = r.1 + 1 then 1 else 0) else c s.castSucc from rfl,
      blkMat_mul]; congr 1; funext r s; by_cases hr : r.1 + 1 < d
    · let r1 : Fin d := ⟨r.1 + 1, hr⟩; have hne : r ≠ r1 := Fin.ne_of_val_ne (Nat.ne_add_one r.1)
      rw [← sum_subset (subset_univ {r, r1}) fun k _ hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have h1 : k.1 ≠ r.1 + 1 := fun e => hk.2 (Fin.ext e)
          simp [hr, hk.1, h1], sum_pair hne]
      simp only [r1, hr, ↓reduceIte, hne.symm, Nat.ne_add_one r.1, Complex.ofReal_one, one_mul,
        add_zero, zero_add, smul_neg, smul_zero, neg_mul]
      by_cases h1 : s.1 = r.1 + 1; · simp [h1, show ¬r.1 + 1 < r.1 by omega]
      by_cases h2 : s.1 = r.1; · simp [h2]
      by_cases h3 : s.1 < r.1
      · simp [h1, h2, h3, show s.1 < r.1 + 1 by omega,
          show r.1 + 1 - s.1 = r.1 - s.1 + 1 by omega, pow_succ', smul_smul, mul_comm z]
      · simp [h1, h2, h3, show ¬s.1 < r.1 + 1 by omega]
    · simp only [hr, ↓reduceIte, Complex.ofReal_one, one_mul, linQ]
      refine sum_congr rfl fun k _ => ?_
      by_cases h1 : s.1 = k.1; · cases Fin.ext h1; simp [add_comm]
      by_cases h2 : s.1 < k.1; · simp [h1, h2, h2.le, add_comm]
      simp [h1, h2, show ¬s.1 ≤ k.1 by omega]
  have hq0 : linQ c z ⟨0, hd⟩ = pEval d c z := by
    simp only [linQ, pEval, Nat.zero_le, ↓reduceIte, Nat.sub_zero, smul_add, sum_add_distrib]
    rw [Fin.sum_univ_castSucc, add_comm, sum_eq_single ⟨d - 1, by omega⟩
      (fun k _ hk => by rw [if_neg fun e => hk (Fin.ext (by dsimp; omega)), smul_zero]) (by simp)]
    simp [show d - 1 + 1 = d by omega, smul_smul, ← pow_succ, Fin.last, add_comm]
  refine (congr_arg (linSi d m * ·) (by
    rw [mul_assoc, hLV]; dsimp only [linW]; rw [blkMat_mul]; congr 1; funext a s
    by_cases ha : a.1 + 1 < d
    · rw [sum_eq_single a (fun _ _ hk => by simp [hk.symm, ha.ne]) (by simp)]; simp [ha]
    · by_cases hs0 : s.1 = 0
      · rw [sum_eq_single a (fun k _ hk => by
          have := Fin.val_ne_of_ne hk; simp [hk.symm, show k.1 + 1 < d by omega, hs0]) (by simp)]
        simp [show s = ⟨0, hd⟩ from Fin.ext hs0, ha, hq0]
      · let ks : Fin d := ⟨s.1 - 1, by omega⟩
        have hne : a ≠ ks := Fin.ne_of_val_ne (by dsimp [ks]; omega)
        rw [← sum_subset (subset_univ {a, ks}) fun k _ hk => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            have := Fin.val_ne_of_ne hk.1
            have h1 : s.1 ≠ k.1 + 1 := fun e => hk.2 (Fin.ext (by dsimp [ks]; omega))
            simp [show k.1 + 1 < d by omega, h1], sum_pair hne]
        simp [ks, show a.1 + 1 = d by omega, hs0, hne, s.2, show s.1 - 1 + 1 = s.1 by omega])).trans
    (shMul (pEval d c z))
private lemma lin_isUnit {d m : ℕ} (hd : 1 ≤ d) {c : Fin (d + 1) → SqMat m} {z : ℂ} (hp : IsUnit
    (pEval d c z)) : IsUnit (z • linA c + linB c) := by
  have hu : IsUnit (blkMat fun r s : Fin d =>
      if r = s then (if r.1 = 0 then pEval d c z else 1) else 0) :=
    isUnit_of_mul1 (B := blkMat fun r s =>
      if r = s then (if r.1 = 0 then (pEval d c z)⁻¹ else 1) else 0) (by
        rw [blkDiag_mul, ← blkMat_one]; congr 1; funext r s
        by_cases h : r.1 = 0 <;> simp [h, mul_inv_unit hp])
  have h := (isUnit_iff_isUnit_det _).mp ((lin_elim hd c z 1).2.2.2 rfl ▸ hu)
  simp only [det_mul] at h; exact (isUnit_iff_isUnit_det _).mpr
    (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right h)))
private def lMonInv {d : ℕ} (k : ℕ) (z : ℂ) (r s : Fin d) : ℂ := if s.1 + 1 < d then
    if r.1 ≤ s.1 ∧ s.1 < k then -z ^ ((r.1 : ℤ) - 1 - s.1)
    else if k ≤ s.1 ∧ s.1 < r.1 then z ^ ((r.1 : ℤ) - 1 - s.1) else 0
  else z ^ ((r.1 : ℤ) - k)
private lemma cauchyProj_mono {m : ℕ} (M : ℕ) (hM : 2 ≤ M) (P₀ : SqMat m) (hP₀ : P₀ * P₀ =
    P₀) :
    let c : Fin (2 * M + 1) → SqMat m := fun j =>
      if j.1 = M then 1 - P₀ else if j.1 = M + 1 then P₀ else 0
    cProj (linA c) (linB c) = blkMat (d := 2 * M) fun r s =>
      if r = s then (if r.1 < M then 1 else if r.1 = M then P₀ else 0) else 0 := by
  intro c; let d := 2 * M
  have hmon {k} (hk : k < d) {z : ℂ} (hz : z ≠ 0) (r s : Fin d) :
      (∑ l : Fin d, (if r.1 + 1 < d then (if l = r then -z else if l.1 = r.1 + 1 then 1 else 0)
        else if l.1 = k then 1 else 0) * lMonInv k z l s) = if r = s then 1 else 0 := by
    have hzp (a b : ℤ) : z * z ^ (a - 1 - b) = z ^ (a - b) := by
      rw [← zpow_one_add₀ hz]; exact congr_arg _ (by omega)
    by_cases hr : r.1 + 1 < d
    · let r1 : Fin d := ⟨r.1 + 1, hr⟩; have hne : r ≠ r1 := Fin.ne_of_val_ne (Nat.ne_add_one r.1)
      rw [← sum_subset (subset_univ {r, r1}) fun l _ hl => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          have h1 : l.1 ≠ r.1 + 1 := fun e => hl.2 (Fin.ext e)
          simp [hr, hl.1, h1], sum_pair hne]
      simp only [r1, hr, ↓reduceIte, hne.symm, neg_mul, one_mul, lMonInv]
      by_cases hs : s.1 + 1 < d; swap
      · simp [hs, show r ≠ s from fun e => hs (e ▸ hr), ← zpow_one_add₀ hz,
          show (1 : ℤ) + (r.1 - k) = (r.1 + 1 : ℕ) - k by push_cast; omega]
      by_cases hsk : s.1 < k <;> by_cases e : r = s
      · subst e; simp [hs, hsk, show (r.1 : ℤ) - 1 - r.1 = -1 by omega, hz]
      · have := Fin.val_ne_of_ne e; by_cases h : r.1 < s.1 <;> simp [hs, hsk,
          show ¬k ≤ s.1 by omega, e, h, show r.1 ≤ s.1 ↔ r.1 < s.1 by omega,
          show r.1 + 1 ≤ s.1 ↔ r.1 < s.1 by omega, hzp]
      · simp [hs, hsk, show k ≤ s.1 by omega, e]
      · have := Fin.val_ne_of_ne e; by_cases h : s.1 < r.1 <;> simp [hs, hsk,
          show k ≤ s.1 by omega, e, h, show s.1 < r.1 + 1 ↔ s.1 < r.1 by omega, hzp]
    · rw [sum_eq_single ⟨k, hk⟩ (fun l _ hl => by
        have h1 : l.1 ≠ k := fun e => hl (Fin.ext e); simp [hr, h1]) (by simp)]
      by_cases hs : s.1 + 1 < d
      · simp only [lMonInv, if_neg hr, ↓reduceIte, one_mul, if_pos hs]
        split_ifs <;> first | rfl | omega
      · simp [lMonInv, hs, show r = s from Fin.ext (by omega)]
  let fA (k : ℕ) (z : ℂ) (r s : Fin d) : ℂ := if s.1 + 1 < d then -z * lMonInv k z r s else 0
  have hcl : c (.last d) = 0 := by simp [c, show d ≠ M by omega, show d ≠ M + 1 by omega]
  have hpr (t) : (eCircle t • linA c + linB c)⁻¹ * (eCircle t • linA c) =
      blkMat fun r s => fA (M + 1) (eCircle t) r s • P₀ + fA M (eCircle t) r s • (1 - P₀) := by
    have hA : eCircle t • linA c = blkMat (d := d) fun r s =>
        if r.1 + 1 < d ∧ s = r then (-eCircle t) • 1 else 0 := ext fun i j => by
      obtain ⟨⟨r, _⟩, rfl⟩ := finProdFinEquiv.surjective i
      obtain ⟨⟨s, _⟩, rfl⟩ := finProdFinEquiv.surjective j
      simp only [Matrix.smul_apply, smul_eq_mul, linA, blkMat, symm_apply_apply,
        show c (.last (2 * M)) = 0 from hcl]
      by_cases h1 : r.1 + 1 < 2 * M <;> by_cases h2 : s = r <;>
        by_cases h3 : s.1 + 1 = 2 * M <;> simp [d, h1, h2, h3]
    have hAB : eCircle t • linA c + linB c = blkMat (d := d) fun r s => if r.1 + 1 < d then
        (if s = r then -eCircle t else if s.1 = r.1 + 1 then 1 else 0) • 1 else c s.castSucc :=
      ext fun i j => by
        obtain ⟨⟨r, _⟩, rfl⟩ := finProdFinEquiv.surjective i
        obtain ⟨⟨s, _⟩, rfl⟩ := finProdFinEquiv.surjective j
        rw [hA]; simp only [Matrix.add_apply, linB, blkMat, symm_apply_apply]
        by_cases h1 : r.1 + 1 < 2 * M
        · simp only [d, if_pos h1]
          by_cases h2 : s = r
          · subst h2; simp [h1]
          · by_cases h3 : s.1 = r.1 + 1 <;> simp [h2, h3]
        · simp [d, h1]
    rw [inv_eq_right_inv (B := blkMat fun r s => lMonInv (M + 1) (eCircle t) r s • P₀ +
        lMonInv M (eCircle t) r s • (1 - P₀)) (by
      rw [hAB, blkMat_mul, ← blkMat_one]
      refine congr_arg blkMat (funext fun r => funext fun s => Eq.symm ?_)
      have hm1 := hmon (k := M + 1) (by omega) (eCircle_ne_zero t) r s
      have hm0 := hmon (k := M) (by omega) (eCircle_ne_zero t) r s
      trans (∑ l, (if r.1 + 1 < d then if l = r then -eCircle t else if l.1 = r.1 + 1 then 1 else 0
          else if l.1 = M + 1 then 1 else 0) * lMonInv (M + 1) (eCircle t) l s) • P₀ +
        (∑ l, (if r.1 + 1 < d then if l = r then -eCircle t else if l.1 = r.1 + 1 then 1 else 0
          else if l.1 = M then 1 else 0) * lMonInv M (eCircle t) l s) • (1 - P₀)
      · rw [hm1, hm0]; split_ifs <;> simp
      rw [sum_smul, sum_smul, ← sum_add_distrib]; refine (sum_congr rfl fun l _ => ?_).symm
      by_cases hr : r.1 + 1 < d
      · by_cases e1 : l = r <;> by_cases e2 : l.1 = r.1 + 1 <;> simp [hr, e1, e2, smul_add,
          smul_smul, add_comm]
      · have hp1 : P₀ * (1 - P₀) = 0 := by rw [mul_sub, mul_one, hP₀, sub_self]
        have hp2 : (1 - P₀) * P₀ = 0 := by rw [sub_mul, one_mul, hP₀, sub_self]
        have hp3 : (1 - P₀) * (1 - P₀) = 1 - P₀ := by rw [mul_sub, mul_one, hp2, sub_zero]
        by_cases h0 : l.1 = M
        · simp [c, hr, h0, mul_add, hp2, hp3]
        by_cases h1 : l.1 = M + 1 <;> simp [c, hr, h0, h1, mul_add, hP₀, hp1]), hA,
      blkMat_mul]; congr 1; funext r s
    rw [sum_eq_single s (fun l _ hl => by simp [hl.symm]) (by simp)]
    by_cases hs : s.1 + 1 < d <;> simp [fA, hs, smul_add, smul_smul, neg_mul, add_comm]
  have havg {k} (hk : k < d) (r s : Fin d) :
      circleAvg (fun t => fA k (eCircle t) r s) = if r = s ∧ r.1 < k then 1 else 0 := by
    have hp (e : ℤ) (t) : eCircle t * eCircle t ^ e = eCircle t ^ (1 + e) :=
      (zpow_one_add₀ (eCircle_ne_zero t) e).symm
    dsimp only [fA, lMonInv]; by_cases hs : s.1 + 1 < d; swap
    · have hne : ¬(r = s ∧ r.1 < k) := fun ⟨e, h⟩ => by subst e; omega
      simp [hs, hne, circleAvg_const]
    by_cases h1 : r.1 ≤ s.1 ∧ s.1 < k
    · simp only [if_pos hs, if_pos h1, neg_mul, mul_neg, neg_neg, hp, circleAvg_eCircle_zpow]
      by_cases e : r = s
      · simp [e, h1.2]
      · have := Fin.val_ne_of_ne e; simp [e, show (1 : ℤ) + (r.1 - 1 - s.1) ≠ 0 by omega]
    · have hnr : ¬(r = s ∧ r.1 < k) := fun ⟨e, h⟩ => h1 ⟨e.le, e ▸ h⟩
      simp only [if_pos hs, if_neg h1, if_neg hnr]; by_cases h2 : k ≤ s.1 ∧ s.1 < r.1
      · simp only [if_pos h2, neg_mul, hp]
        rw [show (fun t => -eCircle t ^ ((1 : ℤ) + (r.1 - 1 - s.1))) =
            fun t => (-1 : ℂ) * eCircle t ^ ((1 : ℤ) + (r.1 - 1 - s.1)) by simp,
          circleAvg_const_mul, circleAvg_eCircle_zpow,
          if_neg (by omega : (1 : ℤ) + (r.1 - 1 - s.1) ≠ 0), mul_zero]
      · simp only [if_neg h2, mul_zero, circleAvg_const]
  have hfc (k r s) : Continuous fun t => fA k (eCircle t) r s := by
    have hz (n : ℤ) : Continuous fun t => eCircle t ^ n := by
      simp_rw [eCircle, ← Complex.exp_int_mul]; fun_prop
    dsimp only [fA, lMonInv]; split_ifs
    exacts [continuous_eCircle.neg.mul (hz _).neg, continuous_eCircle.neg.mul (hz _),
      by simp only [mul_zero]; exact continuous_const, continuous_const]
  refine ext fun i j => ?_
  simp only [cProj, matAvg, hpr, blkMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [circleAvg_add (f := fun t => fA (M + 1) (eCircle t) _ _ * _)
      (g := fun t => fA M (eCircle t) _ _ * _) ((hfc ..).mul continuous_const)
      ((hfc ..).mul continuous_const), circleAvg_mul_const, circleAvg_mul_const,
    havg (by omega), havg (by omega)]
  rcases finProdFinEquiv.symm i with ⟨r, _⟩; rcases finProdFinEquiv.symm j with ⟨s, _⟩
  by_cases e : r = s; swap; · simp [e]
  subst e; by_cases h1 : r.1 < M; · simp [h1, Nat.lt_succ_of_lt h1]
  by_cases h2 : r.1 = M; · simp [h2]
  · simp [h1, h2, show ¬r.1 < M + 1 by omega]

/-! ### Swan Hermitian Clutching, Hopf Bundle, and Full Bott Periodicity -/

private abbrev S2 : Type := {p : ℂ × ℝ // ‖p.1‖ ^ 2 + p.2 ^ 2 = 1}
private instance : CompactSpace S2 := isCompact_iff_compactSpace.mp <|
  ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc (a := -1) (b := 1))).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) fun p (hp : _ = 1) =>
      ⟨mem_closedBall_zero_iff.mpr (by nlinarith [sq_nonneg p.2, norm_nonneg p.1]),
       by nlinarith [sq_nonneg ‖p.1‖], by nlinarith [sq_nonneg ‖p.1‖]⟩
private def s2Pt : S2 := ⟨(0, -1), by norm_num⟩
private def s2North : S2 := ⟨(0, 1), by norm_num⟩
private def s2Eq (z : S1) : S2 := ⟨(z.1, 0), by simp [mem_sphere_zero_iff_norm.mp z.2]⟩
private abbrev D2 : Type := closedBall (0 : ℂ) 1
private instance : CompactSpace D2 := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
private def s2Cap (sg : ℝ) (hsg : sg ^ 2 = 1) (w : D2) : S2 :=
  ⟨(w.1, sg * sqrt (1 - ‖w.1‖ ^ 2)), by
    rw [mul_pow, hsg, one_mul,
      sq_sqrt (by nlinarith [mem_closedBall_zero_iff.mp w.2, norm_nonneg w.1])]; ring⟩
private def conjS2 : C(S2, S2) :=
  ⟨fun p => ⟨(starRingEnd ℂ p.1.1, p.1.2), by simpa using p.2⟩, by fun_prop⟩
private lemma conjS2_base : conjS2 s2Pt = s2Pt := Subtype.ext (by simp [conjS2, s2Pt])
private lemma s2_mul_conj (p : S2) : p.1.1 * starRingEnd ℂ p.1.1 = 1 - (p.1.2 : ℂ) ^ 2 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; exact_mod_cast eq_sub_iff_add_eq.mpr p.2
private def hopfMat (p : S2) : SqMat 2 :=
  (1 / 2 : ℂ) • !![((1 + p.1.2 : ℝ) : ℂ), starRingEnd ℂ p.1.1; p.1.1, ((1 - p.1.2 : ℝ) : ℂ)]
private abbrev hopfBdl : KBundle S2 where
  n := 2
  P := hopfMat
  cont := continuous_matrix fun i j => by
    have : Continuous fun p : S2 => p.1.1 := continuous_fst.comp continuous_subtype_val
    have : Continuous fun p : S2 => p.1.2 := continuous_snd.comp continuous_subtype_val
    fin_cases i <;> fin_cases j <;> dsimp [hopfMat] <;> fun_prop
  idem p := ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, hopfMat, mul_apply,
      Fin.sum_univ_two, Matrix.smul_apply, of_apply, cons_val_zero, cons_val_one, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one] <;>
      first | ring1 | linear_combination (1 / 4 : ℂ) * s2_mul_conj p
private def hRed : KGrp S2 := kOf hopfBdl - 1
private lemma kUnitEquiv_kOf (E : KBundle Unit) : ((kUnitEquiv (kOf E) : ℤ) : ℂ) = trace (E.P ())
    := by
  have hd {a b} (M : Matrix (Fin a) _ ℂ) (N : Matrix (Fin b) _ ℂ) :
      trace (mDsum M N) = trace M + trace N := by
    simp [trace, Matrix.diag_apply, mRectSum, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have tr {A B : KBundle Unit} (h : kOf A = kOf B) : trace (A.P ()) = trace (B.P ()) := by
    obtain ⟨k, _, _, _, _, _, _, ba, ab⟩ := kOf_eq_iff.mp h
    have := (congr_arg trace (ba ())).symm.trans ((trace_mul_comm ..).trans (congr_arg trace (ab
      ())))
    simpa [hd] using this
  set r := kUnitEquiv (kOf E)
  have he : kOf E = r := kUnitEquiv.injective (map_intCast kUnitEquiv r).symm
  rcases Int.eq_nat_or_neg r with ⟨n, hr | hr⟩ <;> rw [hr] at he ⊢
  · simpa using (tr (by simpa [kOf_triv_natCast] using he : kOf E = kOf (.triv Unit n))).symm
  · have := tr (show kOf (E.dsum (.triv Unit n)) = kOf (.triv Unit 0) by
      simpa [kOf_dsum, kOf_triv_natCast, show kOf (.triv S2 0) = 0 from rfl, add_eq_zero_iff_eq_neg]
        using he)
    simp only [dsum, triv, hd, trace_one, Fintype.card_fin, Nat.cast_zero,
      Int.cast_neg, Int.cast_natCast] at this ⊢; linear_combination -this
private lemma hopfRed_pt {pt : S2} (_ : pt.1.1 = 0) : kMap (.const Unit pt) hRed = 0 :=
  kUnitEquiv.injective <| by
    rw [map_zero, hRed, map_sub, map_sub, map_one, map_one, sub_eq_zero]
    exact Int.cast_injective (α := ℂ) ((kUnitEquiv_kOf _).trans (by
      change trace (hopfMat pt) = ((1 : ℤ) : ℂ); rw [trace_fin_two]; simp [hopfMat]; ring))
private lemma hopfRed_mem_kRed : hRed ∈ KRed S2 s2Pt :=
  (congr_arg kUnitEquiv (hopfRed_pt rfl)).trans (map_zero _)
private lemma s2_hemi_homotopic (f : C(Y, S2)) (sg : ℝ) (hsg : sg ^ 2 = 1) (hf : ∀ y, 0 ≤ sg * (f
    y).1.2) (pt : S2) (hpt : pt.1 = (0, sg)) : MapsHomotopic f (.const Y pt) := by
  have hmem (q : Y × I) : ‖((1 - q.2.1 : ℝ) : ℂ) * (f q.1).1.1‖ ^ 2 +
      (sg * sqrt (1 - (1 - q.2.1) ^ 2 * ‖(f q.1).1.1‖ ^ 2)) ^ 2 = 1 := by
    rw [norm_mul, Complex.norm_real, norm_eq_abs, mul_pow, mul_pow, sq_abs, hsg, one_mul,
      sq_sqrt (sub_nonneg.mpr (mul_le_one₀ (by nlinarith [q.2.2.1, q.2.2.2]) (sq_nonneg _)
        (by nlinarith [(f q.1).2, sq_nonneg (f q.1).1.2])))]; ring
  exact ⟨⟨fun q => ⟨(_, _), hmem q⟩, Continuous.subtype_mk (by
      have : Continuous fun q : Y × I => (f q.1).1.1 := by fun_prop
      have : Continuous fun q : Y × I => q.2.1 := by fun_prop
      fun_prop) hmem⟩,
    fun y => Subtype.ext (Prod.ext (by simp) (by
      dsimp; rw [sub_zero, one_pow, one_mul, show 1 - ‖(f y).1.1‖ ^ 2 = (sg * (f y).1.2) ^ 2 by
        rw [mul_pow, hsg]; linarith [(f y).2], sqrt_sq (hf y), ← mul_assoc, ← sq, hsg,
        one_mul])), fun _ => Subtype.ext (by simp [hpt])⟩
private lemma kMap_conjS2_hopfRed : kMap conjS2 hRed = -hRed := by
  let J : SqMat 2 := !![0, 1; -1, 0]
  have hi : kOf hopfBdl.compl = kOf (hopfBdl.pullback conjS2) :=
    kOf_conj_iso rfl (fun _ => J) (fun _ => -J) continuous_const continuous_const
      (fun _ => ext fun i j => by fin_cases i <;> fin_cases j <;> simp [J])
      fun p => ext fun i j => by
        change hopfMat (conjS2 p) i j = (J * (1 - hopfMat p) * -J) i j
        fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, J, hopfMat, conjS2,
          vecMul, dotProduct, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one] <;> ring
  rw [hRed, map_sub, map_one, kMap_kOf, ← hi]
  linear_combination (kOf_compl hopfBdl).trans (kOf_triv_natCast S2 2)
private lemma unit_conjMul {m : ℕ} (M : SqMat m) :
    IsUnit (1 + Mᴴ * M) := (isUnit_iff_isUnit_det _).mpr <| isUnit_iff_ne_zero.mpr fun hd => by
  obtain ⟨v, hv, hmv⟩ := exists_mulVec_eq_zero_iff.mpr hd
  have h0 : (star v ⬝ᵥ (1 + Mᴴ * M).mulVec v).re = 0 := by simp [hmv]
  rw [add_mulVec, one_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_conjTranspose, star_star, Complex.add_re] at h0
  have hn (w : Fin m → ℂ) : (star w ⬝ᵥ w).re = ∑ i, Complex.normSq (w i) := by
    simp [dotProduct, mul_comm _ (w _), Complex.mul_conj]
  exact hv <| funext fun i => Complex.normSq_eq_zero.mp <| (sum_eq_zero_iff_of_nonneg fun _ _ =>
    Complex.normSq_nonneg _).mp (le_antisymm
      (by linarith [hn v, hn (M.mulVec v), sum_nonneg fun j (_ : j ∈ Finset.univ) =>
        Complex.normSq_nonneg (M.mulVec v j)]) (sum_nonneg fun _ _ => Complex.normSq_nonneg _))
      i (mem_univ i)
private def grInc {m : ℕ} (b : Bool) (M : SqMat m) : CMat (m + m) m := colJoin (cond b 1 M) (cond b
    M 1)
private def grPrj {m : ℕ} (b : Bool) (M : SqMat m) : CMat m (m + m) :=
  let R := (1 + Mᴴ * M)⁻¹; rowJoin (cond b R (R * Mᴴ)) (cond b (R * Mᴴ) R)
private lemma grPrj_mul_inc {m : ℕ} (b : Bool) (M : SqMat m) : grPrj b M * grInc b M = 1 := by
  have h : (1 + Mᴴ * M)⁻¹ + (1 + Mᴴ * M)⁻¹ * (Mᴴ * M) = 1 := by
    simpa [mul_add] using inv_mul_unit (unit_conjMul M)
  cases b <;> simpa [grPrj, grInc, rowJoin_mul_colJoin, Matrix.mul_assoc, add_comm] using h
private lemma grInc_dual {m : ℕ} {M N : SqMat m} (hNM : N * M = 1) : grInc false N * M = grInc true
    M := ext fun i _ => by
  obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective i
  · simp only [grInc, colJoin, mul_apply, Bool.cond_false, symm_apply_apply]
    simp [← mul_apply, hNM]
  · rw [mul_apply]; simp only [grInc, colJoin, symm_apply_apply, Bool.cond_false, Bool.cond_true,
      one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, if_pos (Finset.mem_univ a)]
private lemma grPrj_dual {m : ℕ} {M N : SqMat m} (hMN : M * N = 1) (hNM : N * M = 1) : M * grPrj
    true M = grPrj false N := by
  have h1 : M * (1 + Mᴴ * M)⁻¹ = (1 + Nᴴ * N)⁻¹ * Nᴴ := by
    rw [inv_eq_right_inv (B := N * (1 + Nᴴ * N)⁻¹ * Nᴴ) (by
      calc (1 + Mᴴ * M) * (N * (1 + Nᴴ * N)⁻¹ * Nᴴ)
          = Mᴴ * ((1 + Nᴴ * N) * (1 + Nᴴ * N)⁻¹) * Nᴴ := by
              simp only [add_mul, mul_add, one_mul, mul_assoc]; rw [← mul_assoc M N, hMN, one_mul,
                ← mul_assoc Mᴴ Nᴴ, ← conjTranspose_mul, hNM, conjTranspose_one, one_mul, add_comm]
        _ = 1 := by rw [mul_inv_unit (unit_conjMul N), mul_one, ← conjTranspose_mul,
                        hNM, conjTranspose_one]), ← mul_assoc, ← mul_assoc, hMN, one_mul]
  have h2 : M * ((1 + Mᴴ * M)⁻¹ * Mᴴ) = (1 + Nᴴ * N)⁻¹ := by
    rw [← mul_assoc, h1, mul_assoc, ← conjTranspose_mul, hMN, conjTranspose_one, mul_one]
  refine ext fun i j => ?_; obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective j
  · simp only [grPrj, rowJoin, mul_apply, Bool.cond_true, Bool.cond_false, symm_apply_apply]
    exact congr_fun (congr_fun h1 i) a
  · simp only [grPrj, rowJoin, mul_apply, Bool.cond_true, Bool.cond_false, symm_apply_apply]
    exact congr_fun (congr_fun h2 i) a
private lemma continuous_grInc {m : ℕ} (b : Bool) {M : Y → SqMat m} (hM : Continuous M) : Continuous
    fun y => grInc b (M y) := continuous_matrix fun i _ => by
  dsimp [grInc, colJoin]; cases finSumFinEquiv.symm i <;> cases b <;> dsimp [cond] <;> fun_prop
private lemma continuous_grPrj {m : ℕ} (b : Bool) {M : Y → SqMat m} (hM : Continuous M) : Continuous
    fun y => grPrj b (M y) := by
  have hc : Continuous fun y => (M y)ᴴ :=
    continuous_matrix fun i j => Complex.continuous_conj.comp (cEntry hM j i)
  have hi := cMatInv (continuous_const.add (cMatMul hc hM)) fun y => unit_conjMul _
  have hm1 := cMatMul hi hc
  exact continuous_matrix fun i j => by
    dsimp only [grPrj, rowJoin]; cases finSumFinEquiv.symm j <;> cases b <;>
      first | exact cEntry hi i _ | exact cEntry hm1 i _
private lemma cont_homogExt {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompactSpace X] [CompactSpace (sphere (0 : E) 1)]
    [DecidableEq E] {g : X × sphere (0 : E) 1 → F} (hg : Continuous g) : Continuous fun p : X × E =>
      if h : p.2 = 0 then (0 : F) else ‖p.2‖ • g (p.1, ⟨‖p.2‖⁻¹ • p.2,
        by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩) := by
  classical
  refine continuous_iff_continuousAt.mpr fun ⟨x₀, v₀⟩ => ?_
  by_cases hv : v₀ = 0
  · subst hv; rcases isEmpty_or_nonempty (sphere (0 : E) 1) with hs | _
    · exact continuousAt_const.congr <| .of_forall fun ⟨_, v⟩ => by
        by_cases h : v = 0; · dsimp only; rw [dif_pos h]
        exact (hs.false ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
          ).elim
    rcases isEmpty_or_nonempty X with hX | _
    · exact (hX.false x₀).elim
    obtain ⟨q₀, _, hq₀⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := X × sphere (0 : E)
      1)) hg.norm.continuousOn
    let C := ‖g q₀‖ + 1; have hC : 0 < C := by positivity
    refine Metric.tendsto_nhds.mpr fun ε hε => ((continuous_norm.comp continuous_snd
      ).continuousAt.eventually (gt_mem_nhds (by simpa using div_pos hε hC))).mono fun p hw => ?_
    rcases p with ⟨x, v⟩; have hw' : ‖v‖ < ε / C := hw
    change dist (if h : v = 0 then _ else _) (if h : (0 : E) = 0 then _ else _) < ε
    rw [dif_pos rfl]; by_cases h : v = 0; · rw [dif_pos h]; simpa using hε
    rw [dif_neg h, dist_zero_right, norm_smul]
    exact ((mul_le_mul_of_nonneg_left ((hq₀ (mem_univ _)).trans (lt_add_one _).le)
      (norm_nonneg _)).trans_eq (by rw [norm_norm])).trans_lt
        ((mul_lt_mul_of_pos_right hw' hC).trans_eq (div_mul_cancel₀ ε hC.ne'))
  · have hU := (isOpen_ne.preimage continuous_snd).mem_nhds (x := (x₀, v₀)) hv
    let s₀ : sphere (0 : E) 1 :=
      ⟨‖v₀‖⁻¹ • v₀, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
    let nrm (v : E) : sphere (0 : E) 1 := if h : v = 0 then s₀
      else ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
    have hn : ContinuousAt (nrm ∘ Prod.snd) (x₀, v₀) :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.mpr <| ((continuousAt_snd.norm.inv₀
        (norm_ne_zero_iff.mpr hv)).smul continuousAt_snd).congr
          (mem_of_superset hU fun _ (h : _ ≠ 0) => by simp [nrm, h])
    exact (continuousAt_snd.norm.smul (hg.continuousAt.comp (continuousAt_fst.prodMk hn))).congr
      (mem_of_superset hU fun p (h : p.2 ≠ 0) => by
        change ‖p.2‖ • g (p.1, nrm p.2) = if hp : p.2 = 0 then _ else _
        dsimp only [nrm]; rw [dif_neg h, dif_neg h])
private def radExt {m : ℕ} (G : X × S1 → SqMat m) (x : X) (w : ℂ) : SqMat m := by
  classical exact if hw : w = 0 then 0 else (‖w‖ : ℂ) • G (x, ⟨w / ‖w‖, by simp [hw]⟩)

omit [TopologicalSpace X] in
private lemma radExt_s1 {m : ℕ} (G : X × S1 → SqMat m) (x : X) (z : S1) : radExt G x z.1 = G (x, z)
    := by simp [radExt, s1_ne_zero z, mem_sphere_zero_iff_norm.mp z.2]
private lemma cont_radS2 {m : ℕ} [CompactSpace X] {G : X × S1 → SqMat m} (hG : Continuous G) :
    Continuous fun p : X × S2 => radExt G p.1 p.2.1.1 :=
  (continuous_matrix (f := fun q : X × ℂ => radExt G q.1 q.2) fun i j => by
    classical
    exact (cont_homogExt (cEntry hG i j)).congr fun ⟨x, w⟩ => by
      change (if hw : w = 0 then 0 else ‖w‖ • G (x, ⟨‖w‖⁻¹ • w, _⟩) i j) = (if hw : w = 0 then (0 :
        Matrix _ _ ℂ) else (‖w‖ : ℂ) • G (x, ⟨w / ‖w‖, _⟩)) i j
      by_cases h : w = 0; · rw [dif_pos h, dif_pos h]; rfl
      rw [dif_neg h, dif_neg h, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
      exact congr_arg ((‖w‖ : ℂ) * G · i j) (Prod.ext rfl (Subtype.ext (by
        simp [div_eq_inv_mul, Complex.real_smul])))).comp
    (continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
private lemma continuous_s2_glue {α : Type} [TopologicalSpace α] {fp fn : X × S2 → α} (hfp :
    Continuous fp) (hfn : Continuous fn) (heq : ∀ x z, fp (x, s2Eq z) = fn (x, s2Eq z)) : Continuous
    fun p : X × S2 => if 0 ≤ p.2.1.2 then fp p else fn p :=
  Continuous.if_le hfp hfn continuous_const (continuous_snd.comp (continuous_subtype_val.comp
    continuous_snd))
    fun p (hp : 0 = p.2.1.2) => by
      rcases p with ⟨x, q⟩; have hq : ‖q.1.1‖ ^ 2 + q.1.2 ^ 2 = 1 := q.2
      let z : S1 := ⟨q.1.1, mem_sphere_zero_iff_norm.mpr (by nlinarith [hq, hp, norm_nonneg q.1.1])⟩
      exact (show q = s2Eq z from Subtype.ext (Prod.ext rfl hp.symm)) ▸ heq x z
private def clutchMat {m : ℕ} (G : X × S1 → SqMat m) (p : X × S2) : SqMat (m + m) :=
  if 0 ≤ p.2.1.2 then grInc true (radExt G p.1 p.2.1.1) * grPrj true (radExt G p.1 p.2.1.1)
  else grInc false (radExt (fun q => (G q)⁻¹) p.1 p.2.1.1) * grPrj false (radExt (fun q => (G q)⁻¹)
    p.1 p.2.1.1)
private abbrev clutchBdl {m : ℕ} [CompactSpace X] (G : X × S1 → SqMat m) (hG : Continuous G) (hu
    : ∀ p, IsUnit (G p)) : KBundle (X × S2) :=
  ⟨m + m, clutchMat G, continuous_s2_glue (cMatMul (continuous_grInc _ (cont_radS2 hG))
    (continuous_grPrj _ (cont_radS2 hG))) (cMatMul (continuous_grInc _ (cont_radS2
    (cMatInv hG hu))) (continuous_grPrj _ (cont_radS2 (cMatInv hG
    hu))))
    fun x z => by simp only [s2Eq, radExt_s1, ← grInc_dual (inv_mul_unit (hu (x, z))),
      Matrix.mul_assoc, grPrj_dual (mul_inv_unit (hu (x, z))) (inv_mul_unit (hu (x, z)))],
    fun _ => by dsimp only [clutchMat]; split_ifs <;> simp only [Matrix.mul_assoc] <;>
      rw [← Matrix.mul_assoc (grPrj _ _), grPrj_mul_inc, Matrix.one_mul]⟩
private lemma clutch_p_eq {m : ℕ} [CompactSpace X] {G : X × S1 → SqMat m} (hu : ∀ q, IsUnit (G q))
    (p : X × S2) : (0 ≤ p.2.1.2 → clutchMat G p =
      grInc true (radExt G p.1 p.2.1.1) * grPrj true (radExt G p.1 p.2.1.1)) ∧
    (p.2.1.2 ≤ 0 → clutchMat G p = grInc false (radExt (fun q => (G q)⁻¹) p.1 p.2.1.1) * grPrj false
      (radExt (fun q => (G q)⁻¹) p.1 p.2.1.1)) :=
  ⟨fun h => if_pos h, fun h => h.lt_or_eq.elim (fun hn => if_neg hn.not_ge) fun h0 =>
    let z : S1 := ⟨p.2.1.1, mem_sphere_zero_iff_norm.mpr (by
      nlinarith [p.2.2, h0, norm_nonneg p.2.1.1])⟩
    (if_pos h0.symm.le).trans (by
      rw [radExt_s1 G p.1 z, radExt_s1 (fun q => (G q)⁻¹) p.1 z, ← grInc_dual (inv_mul_unit (hu
        (p.1, z))), Matrix.mul_assoc, grPrj_dual (mul_inv_unit (hu (p.1, z)))
        (inv_mul_unit (hu (p.1, z)))])⟩
private lemma clutch_of_triv {m : ℕ} [CompactSpace X] {G : X × S1 → SqMat m} (hG : Continuous G) (hu
    : ∀ q, IsUnit (G q)) (E : KBundle (X × S2)) (ip in_ : X × S2 → CMat E.n m) (pp pn : X × S2 →
    CMat m E.n) (hip : Continuous ip) (hin : Continuous in_) (hpp : Continuous pp) (hpn : Continuous
    pn) (hp : ∀ p, 0 ≤ p.2.1.2 → pp p * ip p = 1 ∧ ip p * pp p = E.P p) (hn : ∀ p, p.2.1.2 ≤ 0 → pn
    p * in_ p = 1 ∧ in_ p * pn p = E.P p) (htr : ∀ x z, in_ (x, s2Eq z) * G (x, z) = ip (x, s2Eq z))
    : KIso (clutchBdl G hG hu) E := by
  have cMp := cont_radS2 hG; have cMn := cont_radS2 (cMatInv hG hu)
  let al (p : X × S2) := if 0 ≤ p.2.1.2 then ip p * grPrj true (radExt G p.1 p.2.1.1)
    else in_ p * grPrj false (radExt (fun q => (G q)⁻¹) p.1 p.2.1.1)
  let bt (p : X × S2) := if 0 ≤ p.2.1.2 then grInc true (radExt G p.1 p.2.1.1) * pp p
    else grInc false (radExt (fun q => (G q)⁻¹) p.1 p.2.1.1) * pn p
  have hba (p) : bt p * al p = clutchMat G p := by
    dsimp [al, bt, clutchMat]; split_ifs with h <;> simp only [Matrix.mul_assoc]
    exacts [by rw [← Matrix.mul_assoc (pp p), (hp p h).1, Matrix.one_mul],
            by rw [← Matrix.mul_assoc (pn p), (hn p (le_of_not_ge h)).1, Matrix.one_mul]]
  have hab (p) : al p * bt p = E.P p := by
    dsimp [al, bt]; split_ifs with h <;> simp only [Matrix.mul_assoc] <;>
      rw [← Matrix.mul_assoc (grPrj _ _), grPrj_mul_inc, Matrix.one_mul]
    exacts [(hp p h).2, (hn p (le_of_not_ge h)).2]
  have hEa (p) : E.P p * al p = al p := by
    dsimp [al]; split_ifs with h
    exacts [by rw [← (hp p h).2, Matrix.mul_assoc, ← Matrix.mul_assoc (pp p), (hp p h).1,
                   Matrix.one_mul],
            by rw [← (hn p (le_of_not_ge h)).2, Matrix.mul_assoc, ← Matrix.mul_assoc (pn p), (hn p
                   (le_of_not_ge h)).1, Matrix.one_mul]]
  have hCb (p) : clutchMat G p * bt p = bt p := by
    dsimp [clutchMat, bt]; split_ifs <;> simp only [Matrix.mul_assoc] <;>
      rw [← Matrix.mul_assoc (grPrj _ _), grPrj_mul_inc, Matrix.one_mul]
  exact .of_raw al bt (continuous_s2_glue (cMatMul hip (continuous_grPrj _ cMp))
      (cMatMul hin (continuous_grPrj _ cMn)) fun x z => by
        change ip _ * grPrj true (radExt G x z.1) = in_ _ * grPrj false (radExt _ x z.1)
        rw [radExt_s1, radExt_s1, ← htr, Matrix.mul_assoc, grPrj_dual (mul_inv_unit (hu _))
          (inv_mul_unit (hu _))])
    (continuous_s2_glue (cMatMul (continuous_grInc _ cMp) hpp)
      (cMatMul (continuous_grInc _ cMn) hpn) fun x z => by
        change grInc true (radExt G x z.1) * pp _ = grInc false (radExt _ x z.1) * pn _
        rw [radExt_s1, radExt_s1, ← grInc_dual (inv_mul_unit (hu _)), Matrix.mul_assoc,
          show G (x, z) * pp (x, s2Eq z) = pn (x, s2Eq z) by
            have q0 : ((x, s2Eq z) : X × S2).2.1.2 = 0 := rfl
            rw [← one_mul (G _), ← (hn (x, s2Eq z) q0.le).1, Matrix.mul_assoc (pn _), htr,
              Matrix.mul_assoc (pn _), (hp (x, s2Eq z) q0.ge).2, ← (hn (x, s2Eq z) q0.le).2, ←
              Matrix.mul_assoc, (hn (x, s2Eq z) q0.le).1, Matrix.one_mul]])
    hEa (fun p => show al p * clutchMat G p = _ by rw [← hba, ← Matrix.mul_assoc, hab, hEa]) hCb
    (fun p => show bt p * E.P p = _ by rw [← hab, ← Matrix.mul_assoc, hba, hCb]) hba hab
private def kClu {m : ℕ} [CompactSpace X] (G : X × S1 → SqMat m) : KGrp (X × S2) := by
  classical exact if h : Continuous G ∧ ∀ q, IsUnit (G q) then kOf (clutchBdl G h.1 h.2) else 0
private lemma kClutch_eq {m : ℕ} [CompactSpace X] {G : X × S1 → SqMat m} (hG : Continuous G) (hu : ∀
    q, IsUnit (G q)) : kClu G = kOf (clutchBdl G hG hu) := dif_pos ⟨hG, hu⟩
private lemma clutch_one_iso {m : ℕ} [CompactSpace X] : KIso (clutchBdl (fun _ : X × S1 => (1
    : SqMat m))
      continuous_const fun _ => isUnit_one) (.triv (X × S2) m) :=
  clutch_of_triv continuous_const (fun _ => isUnit_one) (.triv _ m) (fun _ => 1) (fun _ => 1)
    (fun _ => 1) (fun _ => 1) continuous_const continuous_const continuous_const continuous_const
    (fun _ _ => ⟨mul_one 1, mul_one 1⟩) (fun _ _ => ⟨mul_one 1, mul_one 1⟩) fun _ _ => mul_one 1
private lemma kClutch_one {m : ℕ} [CompactSpace X] : kClu (fun _ : X × S1 => (1 : SqMat m)) = kOf
    (.triv (X × S2) m) :=
  (kClutch_eq continuous_const fun _ => isUnit_one).trans (kOf_iso clutch_one_iso)
private lemma kClutch_homotopic {m : ℕ} [CompactSpace X] {H : (X × I) × S1 → SqMat m} (hH :
    Continuous H) (hu : ∀ p, IsUnit (H p)) : kClu (fun q => H ((q.1, 0), q.2)) = kClu (fun q
    => H ((q.1, 1), q.2)) := by
  rw [kClutch_eq (by fun_prop) fun q => hu ((q.1, 0), q.2),
    kClutch_eq (by fun_prop) fun q => hu ((q.1, 1), q.2)]
  exact kOf_iso (kIso_of_hom ((clutchBdl H hH hu).pullback
    ⟨fun p : (X × S2) × I => ((p.1.1, p.2), p.1.2), by fun_prop⟩))
private lemma kClutch_const_mul {m : ℕ} [CompactSpace X] {G : X × S1 → SqMat m} (hG : Continuous G)
    (hu : ∀ p, IsUnit (G p)) {CL CR : X → SqMat m} (hCL : Continuous CL) (hCR : Continuous CR) (huL
    : ∀ x, IsUnit (CL x)) (huR : ∀ x, IsUnit (CR x)) : kClu (fun q => CL q.1 * G q * CR q.1) =
    kClu G := by
  have cMp := cont_radS2 hG; have cMn := cont_radS2 (cMatInv hG hu)
  rw [kClutch_eq (cMatMul (cMatMul (by fun_prop) hG) (by fun_prop))
    fun q => ((huL q.1).mul (hu q)).mul (huR q.1), kClutch_eq hG hu]
  exact kOf_iso <| clutch_of_triv _ _ (clutchBdl G hG hu) (fun p => grInc true (radExt G
    p.1 p.2.1.1) * CR p.1)
    (fun p => grInc false (radExt (fun q => (G q)⁻¹) p.1 p.2.1.1) * (CL p.1)⁻¹)
    (fun p => (CR p.1)⁻¹ * grPrj true (radExt G p.1 p.2.1.1))
    (fun p => CL p.1 * grPrj false (radExt (fun q => (G q)⁻¹) p.1 p.2.1.1))
    (cMatMul (continuous_grInc _ cMp) (hCR.comp continuous_fst))
    (cMatMul (continuous_grInc _ cMn) ((cMatInv hCL huL).comp
      continuous_fst))
    (cMatMul ((cMatInv hCR huR).comp continuous_fst) (continuous_grPrj _
      cMp))
    (cMatMul (hCL.comp continuous_fst) (continuous_grPrj _ cMn))
    (fun p hp => ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (grPrj _ _), grPrj_mul_inc, one_mul,
        inv_mul_unit (huR p.1)], by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (CR p.1),
        mul_inv_unit (huR p.1), Matrix.one_mul]; exact ((clutch_p_eq hu p).1 hp).symm⟩)
    (fun p hn => ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (grPrj _ _), grPrj_mul_inc, one_mul,
        mul_inv_unit (huL p.1)], by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (CL p.1)⁻¹,
        inv_mul_unit (huL p.1), Matrix.one_mul]; exact ((clutch_p_eq hu p).2 hn).symm⟩)
    fun x z => by
      change grInc false (radExt _ x z.1) * (CL x)⁻¹ * _ = grInc true (radExt G x z.1) * CR x
      simp only [Matrix.mul_assoc, radExt_s1]; rw [← Matrix.mul_assoc (CL x)⁻¹,
        inv_mul_unit (huL x), Matrix.one_mul, ← Matrix.mul_assoc,
        grInc_dual (inv_mul_unit (hu (x, z)))]
private lemma clutch_dsum {m₁ m₂ : ℕ} [CompactSpace X] {G₁ : X × S1 → SqMat m₁} {G₂ : X × S1 → SqMat
    m₂} (h₁ : Continuous G₁) (h₂ : Continuous G₂) (u₁ : ∀ q, IsUnit (G₁ q)) (u₂ : ∀ q, IsUnit (G₂
    q)) : KIso ((clutchBdl G₁ h₁ u₁).dsum (clutchBdl G₂ h₂ u₂))
      (clutchBdl (fun q => mDsum (G₁ q) (G₂ q)) (cont_rectDsum h₁ h₂) fun q =>
        isUnit_of_mul1 (B := mDsum (G₁ q)⁻¹ (G₂ q)⁻¹)
          (by rw [matDsum_mul, mul_inv_unit (u₁ q), mul_inv_unit (u₂ q), matDsum_one])) :=
  let h₁i := cMatInv h₁ u₁; let h₂i := cMatInv h₂ u₂
  (clutch_of_triv _ _ _ (fun p => mRectSum (grInc true (radExt G₁ p.1 p.2.1.1)) (grInc true
    (radExt G₂ p.1 p.2.1.1)))
    (fun p => mRectSum (grInc false (radExt (fun q => (G₁ q)⁻¹) p.1 p.2.1.1))
      (grInc false (radExt (fun q => (G₂ q)⁻¹) p.1 p.2.1.1)))
    (fun p => mRectSum (grPrj true (radExt G₁ p.1 p.2.1.1)) (grPrj true (radExt G₂ p.1 p.2.1.1)))
    (fun p => mRectSum (grPrj false (radExt (fun q => (G₁ q)⁻¹) p.1 p.2.1.1))
      (grPrj false (radExt (fun q => (G₂ q)⁻¹) p.1 p.2.1.1)))
    (cont_rectDsum (continuous_grInc _ (cont_radS2 h₁)) (continuous_grInc _ (cont_radS2
      h₂)))
    (cont_rectDsum (continuous_grInc _ (cont_radS2 h₁i)) (continuous_grInc _ (cont_radS2
      h₂i)))
    (cont_rectDsum (continuous_grPrj _ (cont_radS2 h₁)) (continuous_grPrj _ (cont_radS2
      h₂)))
    (cont_rectDsum (continuous_grPrj _ (cont_radS2 h₁i)) (continuous_grPrj _ (cont_radS2
      h₂i)))
    (fun p hp => ⟨by simp [matRectDsum_mul, grPrj_mul_inc, matDsum_one],
      by simp [matRectDsum_mul, (clutch_p_eq u₁ p).1 hp, (clutch_p_eq u₂ p).1 hp]⟩)
    (fun p hn => ⟨by simp [matRectDsum_mul, grPrj_mul_inc, matDsum_one],
      by simp [matRectDsum_mul, (clutch_p_eq u₁ p).2 hn, (clutch_p_eq u₂ p).2 hn]⟩)
    fun _ _ => by dsimp only [s2Eq]; simp only [matRectDsum_mul, radExt_s1,
      grInc_dual (inv_mul_unit (u₁ _)), grInc_dual (inv_mul_unit (u₂ _))]).symm
private lemma kClutch_dsum {m₁ m₂ : ℕ} [CompactSpace X] {G₁ : X × S1 → SqMat m₁} {G₂ : X × S1 →
    SqMat m₂} (h₁ : Continuous G₁) (h₂ : Continuous G₂) (u₁ : ∀ q, IsUnit (G₁ q)) (u₂ : ∀ q, IsUnit
    (G₂ q)) : kClu (fun q => mDsum (G₁ q) (G₂ q)) = kClu G₁ + kClu G₂ := by
  rw [kClutch_eq h₁ u₁, kClutch_eq h₂ u₂, ← kOf_dsum, kOf_iso (clutch_dsum h₁ h₂ u₁ u₂),
    kClutch_eq]
private lemma clu_iso_hom {m : ℕ} [CompactSpace X] {G₁ G₂ : X × S1 → SqMat m} (h₁ :
    Continuous G₁) (h₂ : Continuous G₂) (u₁ : ∀ q, IsUnit (G₁ q)) (u₂ : ∀ q, IsUnit (G₂ q)) :
    KIso (clutchBdl G₁ h₁ u₁) (clutchBdl G₂ h₂ u₂) → ∃ (CL CR : X → SqMat m) (H : (X × I) ×
    S1 → SqMat m),
      Continuous CL ∧ Continuous CR ∧ Continuous H ∧ (∀ x, IsUnit (CL x)) ∧ (∀ x, IsUnit (CR x)) ∧
      (∀ p, IsUnit (H p)) ∧ (∀ x z, H ((x, 0), z) = CL x * G₁ (x, z) * CR x) ∧
      ∀ x z, H ((x, 1), z) = G₂ (x, z)
  | ⟨al, bt, hal, _, _, pbt, _, hab⟩ => by
    have hEb (p) := idem_left_absorb ((clutchBdl G₁ h₁ u₁).idem p) (pbt p)
    let fn (b : Bool) (G : X × S1 → SqMat m) := cond b G fun q => (G q)⁻¹
    let cap (b : Bool) : C(D2, S2) := ⟨s2Cap (cond b 1 (-1)) (by cases b <;> norm_num),
      by unfold s2Cap; exact Continuous.subtype_mk (by fun_prop) _⟩
    let al' : X × S2 → Matrix (Fin (m + m)) _ ℂ := al
    let bt' : X × S2 → Matrix (Fin (m + m)) _ ℂ := bt
    let U (b : Bool) (p : X × D2) := grPrj b (radExt (fn b G₂) p.1 (cap b p.2).1.1) *
      al' (p.1, cap b p.2) * grInc b (radExt (fn b G₁) p.1 (cap b p.2).1.1)
    have hUc (b) : Continuous (U b) := by
      have c1 : Continuous (fn b G₁) := by cases b; exacts [cMatInv h₁ u₁, h₁]
      have c2 : Continuous (fn b G₂) := by cases b; exacts [cMatInv h₂ u₂, h₂]
      have hc : Continuous fun p : X × D2 => (p.1, cap b p.2) := by fun_prop
      exact cMatMul (cMatMul (continuous_grPrj b ((cont_radS2 c2).comp hc))
        (hal.comp hc)) (continuous_grInc b ((cont_radS2 c1).comp hc))
    have hUu (b p) : IsUnit (U b p) := isUnit_of_mul1
      (B := grPrj b (radExt (fn b G₁) p.1 (cap b p.2).1.1) * bt' (p.1, cap b p.2) *
        grInc b (radExt (fn b G₂) p.1 (cap b p.2).1.1)) <| by
      let q := (p.1, cap b p.2)
      have hpe : clutchMat G₁ q = grInc b (radExt (fn b G₁) p.1 q.2.1.1) *
            grPrj b (radExt (fn b G₁) p.1 q.2.1.1) ∧
          clutchMat G₂ q = grInc b (radExt (fn b G₂) p.1 q.2.1.1) *
            grPrj b (radExt (fn b G₂) p.1 q.2.1.1) := by
        cases b
        · have hs : q.2.1.2 ≤ 0 := by simp [q, cap, s2Cap, neg_nonpos.mpr (sqrt_nonneg _)]
          exact ⟨(clutch_p_eq u₁ q).2 hs, (clutch_p_eq u₂ q).2 hs⟩
        · have hs : 0 ≤ q.2.1.2 := by simp [q, cap, s2Cap, sqrt_nonneg]
          exact ⟨(clutch_p_eq u₁ q).1 hs, (clutch_p_eq u₂ q).1 hs⟩
      dsimp [U]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (grInc b _) (grPrj b _), ← hpe.1, ← Matrix.mul_assoc (clutchMat G₁ q),
        show clutchMat G₁ q * bt' q = bt' q from hEb q, ← Matrix.mul_assoc (al' q), show al' q * bt'
        q = clutchMat G₂ q from hab q, hpe.2, Matrix.mul_assoc (grInc b _), ← Matrix.mul_assoc
        (grPrj b _), grPrj_mul_inc, Matrix.one_mul]
    let d0 : D2 := ⟨0, by simp⟩
    let sc (q : I × S1) : D2 :=
      ⟨q.1.1 * q.2.1, by simp [abs_of_nonneg q.1.2.1, mem_sphere_zero_iff_norm.mp q.2.2, q.1.2.2]⟩
    have : Continuous sc := Continuous.subtype_mk (by fun_prop) _
    have hUpi := cMatInv (hUc true) (hUu true)
    have hupi (p) := isUnit_of_mul1 (inv_mul_unit (hUu true p))
    refine ⟨fun x => U false (x, d0), fun x => (U true (x, d0))⁻¹, fun p => U false (p.1.1, sc
      (p.1.2, p.2)) * G₁ (p.1.1, p.2) * (U true (p.1.1, sc (p.1.2, p.2)))⁻¹,
      (hUc false).comp (by fun_prop), hUpi.comp (by fun_prop),
      cMatMul (cMatMul ((hUc false).comp (by fun_prop)) (by fun_prop))
        (hUpi.comp (by fun_prop)), fun _ => hUu false _, fun _ => hupi _,
      fun _ => ((hUu false _).mul (u₁ _)).mul (hupi _),
      fun _ z => by dsimp; rw [show sc (0, z) = d0 from Subtype.ext (by simp [sc, d0])],
      fun x z => ?_⟩
    have hcap (b) : cap b (sc (1, z)) = s2Eq z :=
      Subtype.ext (by simp [cap, s2Cap, sc, s2Eq, mem_sphere_zero_iff_norm.mp z.2])
    have ep := (clutch_p_eq u₂ (x, s2Eq z)).1 le_rfl
    have en := (clutch_p_eq u₂ (x, s2Eq z)).2 le_rfl; simp only [s2Eq, radExt_s1] at ep en
    have : grInc false (G₂ (x, z))⁻¹ * (U false (x, sc (1, z)) * G₁ (x, z)) =
        grInc false (G₂ (x, z))⁻¹ * (G₂ (x, z) * U true (x, sc (1, z))) := by
      simp only [U, fn, Bool.cond_true, Bool.cond_false, hcap, s2Eq, radExt_s1, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (grInc false _), ← en, grInc_dual (inv_mul_unit (u₁ _)), ←
        Matrix.mul_assoc (grInc false _), grInc_dual (inv_mul_unit (u₂ _)), ← Matrix.mul_assoc
        (grInc true _) (grPrj true _), ← ep]
    dsimp; rw [show U false (x, sc (1, z)) * G₁ (x, z) = G₂ (x, z) * U true (x, sc (1, z)) by
        simpa [← Matrix.mul_assoc, grPrj_mul_inc] using congr_arg (grPrj false (G₂ (x, z))⁻¹ * ·)
          this, mul_assoc, mul_inv_unit (hUu true _), mul_one]
private lemma clu_mul {m : ℕ} [CompactSpace X] {F G : X × S1 → SqMat m} (hF : Continuous F)
    (hG : Continuous G) (uF : ∀ q, IsUnit (F q)) (uG : ∀ q, IsUnit (G q)) : kClu (fun q => F q *
    G q) + kOf (.triv (X × S2) m) = kClu F + kClu G := by
  let R (t : ℝ) : SqMat (m + m) := let a := Real.pi / 2 * t
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks ((cos a : ℂ) • 1) ((-(sin a : ℂ)) • 1) ((sin a
      : ℂ) • 1) ((cos a : ℂ) • 1))
  have hc : Continuous fun t : ℝ => (cos (Real.pi / 2 * t) : ℂ) := by fun_prop
  have hs : Continuous fun t : ℝ => (sin (Real.pi / 2 * t) : ℂ) := by fun_prop
  have : Continuous R := cont_blocks (hc.smul continuous_const)
    (hs.neg.smul continuous_const) (hs.smul continuous_const) (hc.smul continuous_const)
  have hRu (t) : IsUnit (R t) := isUnit_of_mul1 (B := R (-t)) <| by
    have h1 : (cos (Real.pi / 2 * t) : ℂ) ^ 2 + (sin (Real.pi / 2 * t) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq _
    dsimp only [R]; rw [mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_neg,
      reindex_fromBlocks_mul, fromBlocks_multiply]
    rw [← matDsum_one]; congr 1
    ext (_ | _) (_ | _) <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.add_apply, Matrix.zero_apply, mul_smul_comm,
      mul_one, smul_smul, Matrix.smul_apply, smul_eq_mul]
    exacts [by rw [neg_mul, mul_neg, neg_neg, ← add_mul, ← sq, ← sq, h1, one_mul], by ring, by ring,
      by rw [← add_mul, ← sq, ← sq, add_comm, h1, one_mul]]
  have hdu {A B : Matrix (Fin m) _ ℂ} (hA : IsUnit A) (hB : IsUnit B) : IsUnit (mDsum A B) :=
    isUnit_of_mul1 (by rw [matDsum_mul, mul_inv_unit hA, mul_inv_unit hB,
      matDsum_one])
  let H (p : (X × I) × S1) :=
    mDsum (F (p.1.1, p.2)) 1 * R p.1.2 * mDsum (G (p.1.1, p.2)) 1 * R (-p.1.2)
  rw [← kClutch_one, ← kClutch_dsum (cMatMul hF hG) continuous_const (fun q => (uF q).mul
      (uG q)) fun _ => isUnit_one, ← kClutch_dsum hF hG uF uG]
  have hR0 : R 0 = 1 := by simp [R, ← matDsum_one]
  have hp1 : Continuous fun p : (X × I) × S1 => (p.1.1, p.2) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have hp2 : Continuous fun p : (X × I) × S1 => (p.1.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  exact (congr_arg kClu (funext fun _ => by simp [hR0, matDsum_mul])).trans
    ((kClutch_homotopic (cMatMul (cMatMul (cMatMul
        (cont_rectDsum (hF.comp hp1) continuous_const) (this.comp hp2))
        (cont_rectDsum (hG.comp hp1) continuous_const)) (this.comp hp2.neg)) fun _ =>
      (((hdu (uF _) isUnit_one).mul (hRu _)).mul (hdu (uG _) isUnit_one)).mul (hRu _)).trans
      (congr_arg kClu (funext fun _ => by
        dsimp only [H, R, mDsum, mRectSum]
        simp [fromBlocks_multiply])))
private def secS2 (X : Type) [TopologicalSpace X] : C(X, X × S2) := ⟨(·, s2Pt), by fun_prop⟩
private lemma linG_unit {m : ℕ} {P : SqMat m} (hP : P * P = P) (z : S1) : IsUnit (z.1 • P + (1 - P))
    :=
  isUnit_of_mul1 (B := starRingEnd ℂ z.1 • P + (1 - P)) <| by
    have h2 : P * (1 - P) = 0 := by simp [mul_sub, hP]
    simp [add_mul, mul_add, hP, smul_smul, s1_conj_mul z, h2,
      show (1 - P) * P = 0 by simp [sub_mul, hP],
      show (1 - P) * (1 - P) = 1 - P by simp [sub_mul, h2]]
private lemma cLinG (E : KBundle X) : Continuous fun q : X × S1 => q.2.1 • E.P q.1 + (1
    - E.P q.1) := by
  have := E.cont; fun_prop
private lemma clutch_linear_idem [CompactSpace X] (E : KBundle X) : kClu (fun q : X × S1 =>
    q.2.1 • E.P q.1 + (1 - E.P q.1)) =
      kMap pFst (kOf E) * kMap pSnd (kOf hopfBdl) + kMap pFst (kOf E.compl) := by
  let hip (p : S2) : CMat 2 1 := !![1; p.1.1 / ((1 + max p.1.2 0 : ℝ) : ℂ)]
  let hpp (p : S2) : CMat 1 2 := (1 / 2 : ℂ) • !![((1 + p.1.2 : ℝ) : ℂ), starRingEnd ℂ p.1.1]
  let hin (p : S2) : CMat 2 1 :=
    !![starRingEnd ℂ p.1.1 / ((1 - min p.1.2 0 : ℝ) : ℂ); 1]
  let hpn (p : S2) : CMat 1 2 := (1 / 2 : ℂ) • !![p.1.1, ((1 - p.1.2 : ℝ) : ℂ)]
  have hp1 (p : S2) (hp : 0 ≤ p.1.2) : hpp p * hip p = 1 ∧ hip p * hpp p = hopfMat p := by
    have hne : (1 : ℂ) + p.1.2 ≠ 0 := by exact_mod_cast (by linarith : (1 + p.1.2 : ℝ) ≠ 0)
    have hc := s2_mul_conj p; have hc' := (mul_comm ..).trans hc
    exact ⟨ext fun i j => by
        fin_cases i; fin_cases j
        simp [hpp, hip, max_eq_left hp, mul_apply, Fin.sum_univ_two]
        field_simp [hne]; rw [hc']; ring1,
      ext fun i j => by fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, hpp,
        hip, hopfMat, max_eq_left hp, mul_apply, Fin.sum_univ_one, Matrix.smul_apply, of_apply,
        cons_val_zero, cons_val_one, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_one] <;> field_simp [hne]; rw [hc]; ring1⟩
  have hn1 (p : S2) (hp : p.1.2 ≤ 0) : hpn p * hin p = 1 ∧ hin p * hpn p = hopfMat p := by
    let sw : SqMat 2 := !![0, 1; 1, 0]
    let q : S2 := ⟨(starRingEnd ℂ p.1.1, -p.1.2), by simpa using p.2⟩
    have ⟨e1, e2⟩ := hp1 q (neg_nonneg.mpr hp)
    have hi : hin p = sw * hip q := ext fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hin, hip, sw, q, min_eq_left hp, max_eq_left
        (neg_nonneg.mpr hp), sub_eq_add_neg]
    have hr : hpn p = hpp q * sw := ext fun i j => by
      fin_cases i; fin_cases j <;> simp [hpn, hpp, sw, q, sub_eq_add_neg]
    have hsw : sw * sw = 1 := ext fun i j => by fin_cases i <;> fin_cases j <;> simp [sw]
    exact ⟨by rw [hr, hi, Matrix.mul_assoc, ← Matrix.mul_assoc sw, hsw, Matrix.one_mul, e1],
      by rw [hi, hr, Matrix.mul_assoc, ← Matrix.mul_assoc (hip q), e2]; ext i j
         fin_cases i <;> fin_cases j <;> simp [sw, hopfMat, q, mul_apply, Fin.sum_univ_two,
           sub_eq_add_neg, add_comm]⟩
  let e1 : Fin (E.n * 1) ≃ Fin E.n := finCongr (Nat.mul_one E.n)
  have he1 (k : Fin E.n) : (finProdFinEquiv (m := E.n) (n := 1)).symm (e1.symm k) = (k, 0) :=
    finProdFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp [finProdFinEquiv, e1]))
  let emb (hi : S2 → CMat 2 1) (p : X × S2) :=
    colJoin ((matRectKron (E.P p.1) (hi p.2)).submatrix id e1.symm) (1 - E.P p.1)
  let prj (hr : S2 → CMat 1 2) (p : X × S2) :=
    rowJoin ((matRectKron (E.P p.1) (hr p.2)).submatrix e1.symm id) (1 - E.P p.1)
  let T := ((E.pullback (pFst (Y := S2))).tmul (hopfBdl.pullback pSnd)).dsum
    (E.compl.pullback pFst)
  have hid {hi : S2 → CMat 2 1} {hr : S2 → CMat 1 2} (p : X × S2)
      (hh : hr p.2 * hi p.2 = 1 ∧ hi p.2 * hr p.2 = hopfMat p.2) :
      prj hr p * emb hi p = 1 ∧ emb hi p * prj hr p = T.P p := by
    have h1 : (matRectKron (E.P p.1) (hr p.2)).submatrix e1.symm id *
        (matRectKron (E.P p.1) (hi p.2)).submatrix id e1.symm = E.P p.1 := by
      change (matRectKron (E.P p.1) (hr p.2) * matRectKron (E.P p.1) (hi p.2)).submatrix e1.symm
        e1.symm = _; rw [matRectKron_mul, E.idem, hh.1]; ext; simp [matRectKron, he1, one_apply]
    have h2 : (matRectKron (E.P p.1) (hi p.2)).submatrix id e1.symm *
        (matRectKron (E.P p.1) (hr p.2)).submatrix e1.symm id =
        matRectKron (E.P p.1) (hopfMat p.2) := by
      exact (submatrix_mul_equiv ..).trans (congr_arg (fun M => M.submatrix id id)
        ((matRectKron_mul ..).trans (congr_arg₂ _ (E.idem p.1) hh.2)))
    have h01 : (matRectKron (E.P p.1) (hi p.2)).submatrix id e1.symm * (1 - E.P p.1) = 0 :=
      ext fun _ _ => by
        simp only [mul_apply, submatrix_apply, id_eq, matRectKron, he1,
          mul_right_comm _ (hi p.2 _ 0), ← sum_mul]; rw [← mul_apply]; simp [mul_sub, E.idem]
    have h02 : (1 - E.P p.1) * (matRectKron (E.P p.1) (hr p.2)).submatrix e1.symm id = 0 :=
      ext fun _ _ => by
        simp only [mul_apply, submatrix_apply, id_eq, matRectKron, he1, ← _root_.mul_assoc,
          ← sum_mul]; rw [← mul_apply]; simp [sub_mul, E.idem]
    have hc : (1 - E.P p.1) * (1 - E.P p.1) = 1 - E.P p.1 := E.compl.idem p.1
    exact ⟨by simp [prj, emb, rowJoin_mul_colJoin, h1, hc],
      by simp [prj, emb, colJoin_mul_rowJoin, h2, h01, h02, T, tmul, mRectSum,
        hc]; rfl⟩
  have h1 : Continuous fun p : S2 => p.1.1 := continuous_fst.comp continuous_subtype_val
  have h2 : Continuous fun p : S2 => p.1.2 := continuous_snd.comp continuous_subtype_val
  have hcE {hi} (h : Continuous hi) : Continuous (emb hi) := continuous_matrix fun i _ => by
    have := E.cont; dsimp [emb, colJoin, matRectKron]; cases finSumFinEquiv.symm i <;> fun_prop
  have hcP {hr} (h : Continuous hr) : Continuous (prj hr) := continuous_matrix fun _ j => by
    have := E.cont; dsimp [prj, rowJoin, matRectKron]; cases finSumFinEquiv.symm j <;> fun_prop
  rw [kClutch_eq (cLinG E) fun q => linG_unit (E.idem q.1) q.2]
  simpa [T, kOf_dsum, kOf_tmul, ← kMap_kOf] using kOf_iso <| clutch_of_triv (E := T)
    (cLinG E) (fun q => linG_unit (E.idem q.1) q.2)
      (emb hip) (emb hin) (prj hpp) (prj hpn)
      (hcE <| continuous_matrix fun i j => by
        fin_cases i <;> fin_cases j
        · exact continuous_const
        · exact h1.div (by fun_prop) fun p =>
            Complex.ofReal_ne_zero.mpr (by linarith [le_max_right p.1.2 0]))
      (hcE <| continuous_matrix fun i j => by
        fin_cases i <;> fin_cases j
        · exact (Complex.continuous_conj.comp h1).div (by fun_prop) fun p =>
            Complex.ofReal_ne_zero.mpr (by linarith [min_le_right p.1.2 0])
        · exact continuous_const)
      (hcP <| continuous_matrix fun i j => by fin_cases i; fin_cases j <;> dsimp [hpp] <;> fun_prop)
      (hcP <| continuous_matrix fun i j => by fin_cases i; fin_cases j <;> dsimp [hpn] <;> fun_prop)
      (fun p h => hid p (hp1 p.2 h)) (fun p h => hid p (hn1 p.2 h)) fun x z => ext fun i j => by
        obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective i
        · obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective k
          have hPP : (E.P x * E.P x) a j = E.P x a j := by rw [E.idem]
          have hP0 : (E.P x * (1 - E.P x)) a j = 0 := by simp [mul_sub, E.idem]
          simp only [emb, colJoin, mul_apply, symm_apply_apply, submatrix_apply, id_eq, matRectKron,
            he1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, sum_add_distrib,
            mul_right_comm _ (hin _ b 0), ← sum_mul, mul_left_comm _ z.1, ← mul_sum]
          simp only [← mul_apply, hPP, hP0, add_zero]
          fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, hin, hip, s2Eq, of_apply,
            cons_val_zero, cons_val_one, min_self, max_self, sub_zero, add_zero, Complex.ofReal_one,
            div_one]
          exacts [by linear_combination E.P x a j * s1_conj_mul z, by ring]
        · simp only [emb, colJoin, mul_apply, symm_apply_apply]; simp only [← mul_apply]
          exact congr_fun (congr_fun (by
            simp [mul_add, mul_sub, sub_mul, E.idem] :
            (1 - E.P x) * (z.1 • E.P x + (1 - E.P x)) = 1 - E.P x) k) j
private lemma ex_clutch_bundle [CompactSpace X] (E : KBundle (X × S2)) : ∃ (G : X × S1 →
    SqMat E.n) (hG : Continuous G) (hu : ∀ q, IsUnit (G q)), KIso (clutchBdl G hG hu)
        (E.dsum ((E.pullback (secS2 X)).compl.pullback pFst)) := by
  let ES := E.pullback (secS2 X); let F := E.dsum (ES.compl.pullback (pFst (Y := S2)))
  have hNS : KIso (E.pullback ⟨(·, s2North), by fun_prop⟩) ES :=
    have hsc (t : ℝ) : ‖(sin (Real.pi * t) : ℂ)‖ ^ 2 + cos (Real.pi * t) ^ 2 = 1 := by
      rw [Complex.norm_real, norm_eq_abs, sq_abs]; exact Real.sin_sq_add_cos_sq _
    let γ (t : I) : S2 := ⟨(((sin (Real.pi * t.1) : ℝ) : ℂ), cos (Real.pi * t.1)), hsc t.1⟩
    have hγ : Continuous γ := Continuous.subtype_mk (by fun_prop) _
    idemIso_pullback_of_homotopic ⟨⟨fun p => (p.1, γ p.2), continuous_fst.prodMk (hγ.comp
      continuous_snd)⟩,
      fun _ => Prod.ext rfl (Subtype.ext (by simp [γ, s2North])),
      fun _ => Prod.ext rfl (Subtype.ext (by simp [γ, secS2, s2Pt]))⟩ E
  have hcap (sg : ℝ) (hsg : sg ^ 2 = 1) (pt : S2) (hpt : pt.1 = (0, sg))
      (hptS : KIso (E.pullback ⟨(·, pt), by fun_prop⟩) ES) :
      ∃ (ic : X × S2 → CMat F.n E.n) (pr : X × S2 → CMat E.n F.n), Continuous ic ∧ Continuous pr ∧
        ∀ p, 0 ≤ sg * p.2.1.2 → pr p * ic p = 1 ∧ ic p * pr p = F.P p := by
    let S : Set (X × S2) := {p | 0 ≤ sg * p.2.1.2}
    have := isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (by fun_prop) : IsClosed S).isCompact
    obtain ⟨H, h0, h1⟩ := s2_hemi_homotopic ((pSnd (X := X)).comp (inMap S)) sg hsg (·.2) pt hpt
    let fS := (pFst (Y := S2)).comp (inMap S)
    obtain ⟨pr, ic, hpr, hic, _, _, hba, hab⟩ : KIso (F.pullback (inMap S)) (.triv S E.n) :=
      (((idemIso_pullback_of_homotopic (g := (⟨(·, pt), by fun_prop⟩ : C(X, _)).comp fS)
        ⟨⟨fun q => (q.1.1.1, H q), by fun_prop⟩, fun s => Prod.ext rfl (h0 s), fun s => Prod.ext rfl
          (h1 s)⟩ E).trans (hptS.pullback fS)).dsum
        (.refl (ES.compl.pullback fS))).trans ((idemIso_dsum_compl ES).pullback fS)
    have hrm (p : X × S2) : ‖p.2.1.1‖ ^ 2 + (sg * |p.2.1.2|) ^ 2 = 1 := by
      simpa [mul_pow, hsg, sq_abs] using p.2.2
    have hrs (p : X × S2) : (p.1, (⟨(p.2.1.1, sg * |p.2.1.2|), hrm p⟩ : S2)) ∈ S := by
      change 0 ≤ sg * (sg * _); rw [← mul_assoc, ← sq, hsg, one_mul]; positivity
    let ret : C(X × S2, S) := ⟨fun p => ⟨(p.1, ⟨(p.2.1.1, sg * |p.2.1.2|), hrm p⟩), hrs p⟩,
      (continuous_fst.prodMk (((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
        ).prodMk (continuous_const.mul (continuous_abs.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_snd))))).subtype_mk hrm)).subtype_mk hrs⟩
    exact ⟨ic ∘ ret, pr ∘ ret, hic.comp ret.2, hpr.comp ret.2, fun p hp => ⟨hab (ret p), (show ic
      (ret p) * pr (ret p) = F.P (ret p).1 from hba _).trans <| congr_arg F.P <|
        Prod.ext rfl <| Subtype.ext <| Prod.ext rfl <| by
          change sg * |p.2.1.2| = p.2.1.2; rcases sq_eq_one_iff.mp hsg with rfl | rfl
          · rw [one_mul]; exact abs_of_nonneg (by simpa using hp)
          · rw [abs_of_nonpos (by linarith)]; ring⟩⟩
  obtain ⟨ip, pp, hip, hpp, hp⟩ := hcap 1 (by norm_num) s2North rfl hNS
  obtain ⟨in_, pn, hin, hpn, hn⟩ := hcap (-1) (by norm_num) s2Pt rfl (.refl _)
  have hp' (p) (h : 0 ≤ p.2.1.2) := hp p (by linarith)
  have hn' (p) (h : p.2.1.2 ≤ 0) := hn p (by linarith)
  have heq : Continuous fun q : X × S1 => (q.1, s2Eq q.2) :=
    continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)
  exact ⟨fun q => pn (q.1, s2Eq q.2) * ip (q.1, s2Eq q.2), cMatMul (hpn.comp heq)
    (hip.comp heq),
    fun ⟨x, z⟩ => isUnit_of_mul1 (B := pp (x, s2Eq z) * in_ (x, s2Eq z)) (by
      dsimp only; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ip _), (hp' _ le_rfl).2,
        ← (hn' _ le_rfl).2, ← Matrix.mul_assoc (pn _), ← Matrix.mul_assoc (pn _), (hn' _ le_rfl).1,
        Matrix.one_mul, (hn' _ le_rfl).1]),
    clutch_of_triv _ _ F ip in_ pp pn hip hin hpp hpn hp' hn' fun _ _ => by
      dsimp only; rw [← Matrix.mul_assoc, (hn' _ le_rfl).2, ← (hp' _ le_rfl).2, Matrix.mul_assoc,
        (hp' _ le_rfl).1, Matrix.mul_one]⟩
private lemma clu_poly_lin {d m : ℕ} (hd : 1 ≤ d) [CompactSpace X] {c : Fin (d + 1) → X →
    SqMat m} (hc : ∀ j, Continuous (c j)) (hu : ∀ x (z : S1), IsUnit (pEval d (fun j => c j x)
    z.1)) : kClu (fun q : X × S1 => q.2.1 • linA (c · q.1) + linB (c · q.1)) =
      kClu (fun q => pEval d (c · q.1) q.2.1) + kOf (.triv (X × S2) ((d - 1) * m)) := by
  have ⟨hAc, hBc⟩ := continuous_linAB hc
  have htp : Continuous fun p : (X × I) × S1 => ((p.1.2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_snd.comp
      continuous_fst))
  have hzp : Continuous fun p : (X × I) × S1 => p.2.1 := continuous_subtype_val.comp continuous_snd
  have hVc : Continuous fun p : (X × I) × S1 => linV d m p.2.1 p.1.2 := cont_blkMat fun _ _ =>
    by split_ifs
       exacts [continuous_const, ((htp.mul hzp).pow _).smul continuous_const, continuous_const]
  have hWc : Continuous fun p : (X × I) × S1 => linW (c · p.1.1) p.2.1 p.1.2 :=
    cont_blkMat fun _ _ => by
      have hpr1 : Continuous fun p : (X × I) × S1 => p.1.1 := continuous_fst.comp continuous_fst
      have hqc (r : Fin d) : Continuous fun p : (X × I) × S1 => linQ (c · p.1.1) p.2.1 r :=
        continuous_finsetSum Finset.univ fun k _ => by
          by_cases hk : r.1 ≤ k.1; swap; · simp only [if_neg hk]; exact continuous_const
          simp only [if_pos hk]; refine (hzp.pow _).smul (((hc k.castSucc).comp hpr1).add ?_)
          by_cases hd' : k.1 + 1 = d
          · simp only [if_pos hd']; exact hzp.smul ((hc (.last d)).comp hpr1)
          · simp only [if_neg hd']; exact continuous_const
      split_ifs
      exacts [continuous_const, htp.neg.smul (hqc _), continuous_const]
  let H (p : (X × I) × S1) := linSi d m * (linW (c · p.1.1) p.2.1 p.1.2 *
    (p.2.1 • linA (c · p.1.1) + linB (c · p.1.1)) * linV d m p.2.1 p.1.2)
  have hSu : IsUnit (linSi d m) := (lin_elim (m := m) hd (fun _ => 0) 0 0).2.2.1
  have hPc : Continuous fun q : X × S1 => pEval d (c · q.1) q.2.1 := by unfold pEval; fun_prop
  let es : Fin m ⊕ Fin ((d - 1) * m) ≃ Fin d × Fin m := ⟨Sum.elim (⟨0, hd⟩, ·) fun k =>
        let q := finProdFinEquiv.symm k; (⟨q.1.1 + 1, by omega⟩, q.2),
     fun ⟨r, i⟩ => if h : r.1 = 0 then .inl i else .inr (finProdFinEquiv (⟨r.1 - 1, by omega⟩, i)),
     by rintro (_ | k); · rfl
        obtain ⟨⟨_, _⟩, rfl⟩ := finProdFinEquiv.surjective k
        dsimp only [Sum.elim_inr]; simp [finProdFinEquiv.symm_apply_apply],
     fun | ⟨⟨0, _⟩, _⟩ => rfl
         | ⟨⟨r + 1, hr⟩, i⟩ => by
           have hq := finProdFinEquiv.symm_apply_apply ((⟨r, by omega⟩ : Fin (d - 1)), i)
           exact Prod.ext (Fin.ext (congr_arg (· + 1) (congr_arg (·.1.1) hq)))
             (congr_arg (·.2) hq)⟩
  let e := finSumFinEquiv.symm.trans (es.trans finProdFinEquiv)
  rw [← kClutch_const_mul (G := fun q : X × S1 => q.2.1 • linA (c · q.1) + linB (c · q.1))
        (((continuous_subtype_val.comp continuous_snd).smul (hAc.comp continuous_fst)).add (hBc.comp
          continuous_fst)) (fun q => lin_isUnit hd (hu q.1 q.2))
        (CL := fun _ => linSi d m) (CR := fun _ => 1) continuous_const continuous_const
        (fun _ => hSu) (fun _ => isUnit_one),
    show (fun q : X × S1 => linSi d m * (q.2.1 • linA (c · q.1) + linB (c · q.1)) * 1) =
      fun q => H ((q.1, 0), q.2) from funext fun q => by
        simp [H, show linW (c · q.1) q.2.1 0 = 1 by simpa [linW] using blkMat_one d m,
          show linV d m q.2.1 0 = 1 by
            dsimp [linV]; rw [← blkMat_one]; congr 1; funext r s
            by_cases h : s.1 = r.1; · cases Fin.ext h; simp
            have hne : r ≠ s := fun e => h (congr_arg Fin.val e.symm)
            by_cases h2 : s.1 < r.1
            · simp [h, h2, hne, zero_pow (show r.1 - s.1 ≠ 0 by omega)]
            · simp [h, h2, hne]],
    kClutch_homotopic (H := H) (cMatMul continuous_const (cMatMul
      (cMatMul hWc (((continuous_subtype_val.comp continuous_snd).smul (hAc.comp
      (continuous_fst.comp continuous_fst))).add (hBc.comp (continuous_fst.comp continuous_fst))))
      hVc)) (fun p =>
      let ⟨v1, w1, _, _⟩ := lin_elim (m := m) hd (c · p.1.1) p.2.1 p.1.2
      hSu.mul ((w1.mul (lin_isUnit hd (hu p.1.1 p.2))).mul v1)), ← kClutch_one,
    ← kClutch_dsum hPc continuous_const (fun q => hu q.1 q.2) fun _ => isUnit_one,
    ← (fun {m₁ m₂} (e' : Fin m₁ ≃ Fin m₂) (F : X × S1 → SqMat m₁) (hF : Continuous F)
        (uF : ∀ q, IsUnit (F q)) => show kClu (fun q => (F q).submatrix e'.symm e'.symm) =
          kClu F by
        obtain rfl : m₁ = m₂ := by simpa using Fintype.card_congr e'
        let P : SqMat m₁ := of fun i j => if e' i = j then 1 else 0
        have hP : P * Pᵀ = 1 := ext fun a b => by simp [P, mul_apply, one_apply, e'.apply_eq_iff_eq]
        exact (congr_arg kClu (funext fun _ => ext fun _ _ => by
          simp [P, mul_apply, ← e'.eq_symm_apply])).symm.trans (kClutch_const_mul hF uF
            (CL := fun _ => Pᵀ) (CR := fun _ => P) continuous_const continuous_const
            (fun _ => isUnit_of_mul1 (mul_eq_one_comm.mp hP))
            (fun _ => isUnit_of_mul1 hP))) e _ (cont_rectDsum hPc continuous_const)
      fun q => isUnit_of_mul1 (by
        rw [matDsum_mul, mul_inv_unit (hu q.1 q.2), mul_one, matDsum_one])]
  refine congr_arg kClu (funext fun q =>
    ((lin_elim hd (c · q.1) q.2.1 1).2.2.2 rfl).trans <| ext fun i j => ?_)
  obtain ⟨u, rfl⟩ := e.surjective i; obtain ⟨v, rfl⟩ := e.surjective j
  simp only [submatrix_apply, symm_apply_apply]
  obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective u <;>
    obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective v
  · simp [e, es, blkMat, mRectSum]
  · obtain ⟨_, rfl⟩ := finProdFinEquiv.surjective b; simp [e, es, blkMat, mRectSum, Fin.ext_iff]
  · obtain ⟨_, rfl⟩ := finProdFinEquiv.surjective a; simp [e, es, blkMat, mRectSum, Fin.ext_iff]
  · obtain ⟨⟨r₁, i₁⟩, rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨⟨r₂, i₂⟩, rfl⟩ := finProdFinEquiv.surjective b
    have hd1 (r : Fin (d - 1)) (k : Fin m) : (k.1 + m * r.1) / m = r.1 := by
      rw [Nat.add_mul_div_left _ _ k.pos, Nat.div_eq_of_lt k.2, zero_add]
    have hm1 (r : Fin (d - 1)) (k : Fin m) : (finProdFinEquiv (r, k)).modNat = k := Fin.ext
      (by change (k.1 + m * r.1) % m = k.1; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2])
    rcases eq_or_ne r₁ r₂ with rfl | h
    · simp [e, es, blkMat, mRectSum, hd1, hm1, one_apply, Fin.ext_iff]
    · simp [e, es, blkMat, mRectSum, hd1, Fin.val_ne_of_ne h,
        show finProdFinEquiv (r₁, i₁) ≠ finProdFinEquiv (r₂, i₂) from
          fun eq => h (congr_arg Prod.fst (finProdFinEquiv.injective eq))]
private def bottMap (X : Type) [TopologicalSpace X] : KGrp X × KGrp X →+ KGrp (X × S2) where
  toFun p := kMap pFst p.1 + kMap pFst p.2 * kMap pSnd hRed
  map_zero' := by simp
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
private lemma kMap_secS2_bottMap (p : KGrp X × KGrp X) : kMap (secS2 X) (bottMap X p) = p.1 :=
    by
  simp [bottMap, kMap_comp, show pFst.comp (secS2 X) = .id X from rfl, kMap_id,
    kMap_const0 (pSnd.comp (secS2 X)) (fun _ => rfl) hopfRed_mem_kRed]
private lemma zpow_mul_unit {m : ℕ} (M : ℕ) (z : S1) {A : SqMat m} (hA : IsUnit A) : IsUnit (z.1 ^ M
    • A) := isUnit_of_mul1 (B := (z.1 ^ M)⁻¹ • A⁻¹)
    (by simp [smul_smul, pow_ne_zero M (s1_ne_zero z), mul_inv_unit hA])
private lemma laurent_gl {m : ℕ} [CompactSpace Y] [T2Space Y] {G : Y × S1 → SqMat m} (hG :
    Continuous G) (hu : ∀ q, IsUnit (G q)) : ∃ (M : ℕ) (c : Fin (2 * M + 1) → Y → SqMat m), 2 ≤ M ∧
      (∀ j, Continuous (c j)) ∧ ∀ y (z : S1) (s : I), IsUnit (((1 - s.1 : ℝ) : ℂ) • (z.1 ^ M • G (y,
        z)) +
          (s.1 : ℂ) • pEval (2 * M) (fun j => c j y) z.1) := by
  rcases isEmpty_or_nonempty Y with hY | _
  · exact ⟨2, fun _ _ => 0, le_rfl, fun _ => continuous_const, hY.elim⟩
  have : Nonempty S1 := ⟨s1Of 0⟩
  obtain ⟨q₀, _, hq₀⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := Y × S1))
    (continuous_matL1.comp (cMatInv hG hu)).continuousOn
  let K := matL1 (G q₀)⁻¹ + 1; have hK : 0 < K := by linarith [matL1_nonneg (G q₀)⁻¹]
  obtain ⟨M, c, hM, hcc, hcl⟩ := laurent_approx hG (show 0 < (2 * K)⁻¹ by positivity)
  refine ⟨M, c, hM, hcc, fun y z s => ?_⟩
  let A := z.1 ^ M • G (y, z)
  let B := ((1 - s.1 : ℝ) : ℂ) • A + (s.1 : ℂ) • pEval (2 * M) (c · y) z.1
  have hA : IsUnit A := zpow_mul_unit M z (hu (y, z))
  suffices hs : matL1 (A⁻¹ * (A - B)) < 1 by
    have he : A * (1 - A⁻¹ * (A - B)) = B := by
      rw [mul_sub, mul_one, ← mul_assoc, mul_inv_unit hA, one_mul, sub_sub_cancel]
    have hu1 := hA.mul (isUnit_one_sub_of_lt hs); rwa [he] at hu1
  rw [inv_eq_right_inv (B := (z.1 ^ M)⁻¹ • (G (y, z))⁻¹) (by
      dsimp only [A]; rw [smul_mul_smul_comm, mul_inv_cancel₀ (pow_ne_zero M (s1_ne_zero z)),
        one_smul, mul_inv_unit (hu _)]),
    show z.1 ^ M • G (y, z) - (((1 - s.1 : ℝ) : ℂ) • (z.1 ^ M • G (y, z)) + (s.1 : ℂ) • pEval (2
      * M) (c · y) z.1) =
      (s.1 : ℂ) • (z.1 ^ M • G (y, z) - pEval (2 * M) (c · y) z.1) by
        push_cast; simp only [sub_smul, one_smul, smul_sub]; abel, mul_smul_comm, smul_mul_assoc,
    smul_smul,
    show ∀ (a : ℂ) (B : Matrix (Fin m) _ ℂ), matL1 (a • B) = ‖a‖ * matL1 B from
      fun _ _ => by simp [matL1, ← mul_sum]]
  exact (mul_le_of_le_one_left (matL1_nonneg _)
    (by simp [mem_sphere_zero_iff_norm.mp z.2, abs_of_nonneg s.2.1, s.2.2])).trans_lt <|
    (matL1_mul_le ..).trans_lt <| (mul_le_mul ((hq₀ (mem_univ _)).trans (lt_add_one _).le) (hcl y
      z).le (matL1_nonneg _) hK.le).trans_lt
      (by change K * (2 * K)⁻¹ < 1; rw [_root_.mul_inv_rev, mul_inv_cancel_left₀ hK.ne']; norm_num)
private lemma bottMap_surj (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    Function.Surjective (bottMap X) := by
  let S := (bottMap X).range
  have hf (a : KGrp X) : kMap (pFst (Y := S2)) a ∈ S := ⟨(a, 0), by simp [bottMap]⟩
  have hl (E : KBundle X) : kClu (fun q : X × S1 => q.2.1 • E.P q.1 + (1 - E.P q.1)) ∈ S :=
    clutch_linear_idem E ▸ ⟨(kOf E + kOf E.compl, kOf E), by simp [bottMap, hRed]; ring⟩
  have hb (E : KBundle (X × S2)) : kOf E ∈ S := by
    obtain ⟨G, hGc, hGu, hiso⟩ := ex_clutch_bundle E
    rw [eq_sub_iff_add_eq.mpr ((kOf_dsum ..).symm.trans ((kOf_iso hiso).symm.trans (kClutch_eq
      hGc hGu).symm))]
    refine S.sub_mem ?_ (kMap_kOf (pFst (X := X) (Y := S2)) _ ▸ hf _)
    obtain ⟨M, c, hM, hcc, hsu⟩ := laurent_gl hGc hGu
    have hsh (k : ℕ) : kClu (fun q : X × S1 => q.2.1 ^ k • G q) ∈ S → kClu G ∈ S := by
      induction k with
      | zero => simp
      | succ k ih =>
        refine fun h => ih ?_
        have hm := clu_mul (F := fun q : X × S1 => q.2.1 • (1 : Matrix (Fin E.n) _ ℂ))
          (G := fun q => q.2.1 ^ k • G q) (by fun_prop) (by fun_prop)
          (fun q => by simpa using zpow_mul_unit 1 q.2 isUnit_one) fun q =>
          zpow_mul_unit k q.2 (hGu q)
        simp only [smul_mul_assoc, one_mul, smul_smul, ← pow_succ'] at hm
        rw [show kClu (fun q : X × S1 => q.2.1 ^ k • G q) = kClu (fun q => q.2.1 ^ (k + 1) • G
          q) + kMap pFst (kOf (.triv X E.n)) - kClu (fun q => q.2.1 • (triv X E.n).P
          q.1 +
              (1 - (triv X E.n).P q.1)) by
            simp only [sub_self, add_zero, kMap_kOf]; linear_combination -hm]
        exact S.sub_mem (S.add_mem h (hf _)) (hl (.triv X E.n))
    refine hsh M ?_
    have hPu (x) (z : S1) : IsUnit (pEval (2 * M) (c · x) z.1) := by simpa using hsu x z 1
    have ⟨hAc, hBc⟩ := continuous_linAB hcc; have hLu (x z) := lin_isUnit (by omega) (hPu x z)
    let Qb := cauchyBundle _ _ hAc hBc hLu
    obtain ⟨Hl, hHlc, hHlu, hCu, hHl0, hHl1⟩ := linear_factor_homotopy hAc hBc hLu
    have hPc : Continuous fun q : X × S1 => pEval (2 * M) (c · q.1) q.2.1 := by
      unfold pEval; fun_prop
    have hpr : Continuous fun p : (X × I) × S1 => (p.1.1, p.2) := by fun_prop
    have hHs := kClutch_homotopic (H := fun p : (X × I) × S1 =>
      ((1 - p.1.2.1 : ℝ) : ℂ) • (p.2.1 ^ M • G (p.1.1, p.2)) + (p.1.2.1 : ℂ) • pEval (2 * M) (c ·
        p.1.1) p.2.1)
      (have ht : Continuous fun p : (X × I) × S1 => ((p.1.2 : ℝ) : ℂ) :=
         Complex.continuous_ofReal.comp
           (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
       have h1 : Continuous fun p : (X × I) × S1 => ((1 - p.1.2.1 : ℝ) : ℂ) :=
         Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp
           (continuous_snd.comp continuous_fst)))
       (h1.smul (((continuous_subtype_val.comp continuous_snd).pow M).smul (hGc.comp hpr))).add
         (ht.smul (hPc.comp hpr)))
      fun p => hsu p.1.1 p.2 p.1.2
    simp only [Icc.coe_zero, Icc.coe_one, sub_zero, sub_self, Complex.ofReal_one,
      Complex.ofReal_zero, one_smul, zero_smul, add_zero, zero_add] at hHs
    rw [hHs, eq_sub_of_add_eq (clu_poly_lin (by omega) hcc hPu).symm,
      show _ = fun q : X × S1 => Hl ((q.1, 0), q.2) from funext fun q => (hHl0 q.1 q.2).symm,
      kClutch_homotopic hHlc hHlu,
      show (fun q : X × S1 => Hl ((q.1, 1), q.2)) = fun q => (linA (c · q.1) * Qb.P q.1 + linB (c ·
        q.1) * (1 - Qb.P q.1)) * (q.2.1 • Qb.P q.1 + (1 - Qb.P q.1)) * 1 from funext fun q => (hHl1
        q.1 q.2).trans (mul_one _).symm,
      kClutch_const_mul (G := fun q : X × S1 => q.2.1 • Qb.P q.1 + (1 - Qb.P q.1))
        (CL := fun x => linA (c · x) * Qb.P x + linB (c · x) * (1 - Qb.P x)) (CR := fun _ => 1)
        (cLinG Qb) (fun q => linG_unit (Qb.idem q.1) q.2)
        ((cMatMul hAc Qb.cont).add (cMatMul hBc (continuous_const.sub Qb.cont)))
        continuous_const hCu fun _ => isUnit_one]
    exact S.sub_mem (hl Qb) (hf (kOf (.triv X ((2 * M - 1) * E.n))))
  exact ind fun ⟨E, F⟩ => show kMk E F ∈ S from (kMk_eq_sub E F).symm ▸ S.sub_mem (hb E)
    (hb F)
private def cMon (M : ℕ) (E : KBundle X) (j : Fin (2 * M + 1)) (x : X) : SqMat E.n := if j.1 = M
    then 1 - E.P x else if j.1 = M + 1 then E.P x else 0
private lemma pEval_cMon {M : ℕ} (hM : 2 ≤ M) (E : KBundle X) (x : X) (z : S1) : pEval (2 *
    M) (cMon M E · x) z.1 = z.1 ^ M • (z.1 • E.P x + (1 - E.P x)) := by
  let j0 : Fin (2 * M + 1) := ⟨M, by omega⟩; let j1 : Fin (2 * M + 1) := ⟨M + 1, by omega⟩
  dsimp [pEval, cMon]
  rw [← sum_subset (subset_univ {j0, j1}) fun j _ hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, j0, j1] at hj
      simp [hj],
    sum_pair (Fin.ne_of_val_ne (by dsimp [j0, j1]; omega))]
  simp only [j0, j1, ↓reduceIte, show M + 1 ≠ M by omega, pow_succ, smul_add, smul_smul]; abel
private lemma kOf_mono_cauchy (M : ℕ) (hM : 2 ≤ M) (E : KBundle X) :
    have hc (j) : Continuous (cMon M E j) := by
      unfold cMon; split_ifs <;> first | exact E.compl.cont | exact E.cont | exact continuous_const
    kOf (cauchyBundle _ _ (continuous_linAB hc).1 (continuous_linAB hc).2 fun x z =>
      lin_isUnit (by omega) ((pEval_cMon hM E x z).symm ▸ zpow_mul_unit M z (linG_unit (E.idem x)
        z))) =
      kOf E + kOf (.triv X (M * E.n)) := by
  intro hc; let D (r : Fin (2 * M)) (x : X) : SqMat E.n :=
    if r.1 < M then 1 else if r.1 = M then E.P x else 0
  let B (r) (x) := blkMat fun i j : Fin (2 * M) => if i = r ∧ j = r then D r x else 0
  have hDc (r) : Continuous (D r) := by
    dsimp only [D]; split_ifs; exacts [continuous_const, E.cont, continuous_const]
  have hDi (r x) : D r x * D r x = D r x := by dsimp only [D]; split_ifs <;> simp [E.idem]
  have hsum : (fun x => cProj (linA (cMon M E · x)) (linB (cMon M E · x))) =
      fun x => ∑ r, B r x := funext fun x =>
    (cauchyProj_mono M hM (E.P x) (E.idem x)).trans <| ext fun i j => by
      obtain ⟨⟨r₁, a₁⟩, rfl⟩ := finProdFinEquiv.surjective i
      obtain ⟨⟨r₂, a₂⟩, rfl⟩ := finProdFinEquiv.surjective j
      simp only [Matrix.sum_apply, B, blkMat, symm_apply_apply]
      by_cases e : r₁ = r₂
      · subst e; rw [sum_eq_single r₁ (fun r _ hr => by simp [hr.symm]) (by simp)]; simp [D]
      · rw [if_neg e]; exact (sum_eq_zero fun r _ => by
          rw [if_neg fun h : r₁ = r ∧ r₂ = r => e (h.1.trans h.2.symm)]; rfl).symm
  generalize_proofs p1 p2 p3
  rw [← kIdx_fin (cauchyBundle _ _ p1 p2 p3).cont (cauchyBundle _ _ p1 p2 p3).idem]
  dsimp only [cauchyBundle]
  rw [hsum, kIdx_orth_sum univ B (fun r _ => cont_blkMat fun _ _ => by
        have := hDc r; split_ifs <;> fun_prop)
      (fun r _ x => by
        rw [blkMat_mul]; congr 1; funext i j
        rw [sum_eq_single r (fun k _ hk => by simp [hk]) (by simp)]
        by_cases hi : i = r <;> by_cases hj : j = r <;> simp [hi, hj, hDi])
      (fun r₁ _ r₂ _ h x => ext fun i j => by
        dsimp only [B]; rw [blkMat_mul]; simp only [blkMat, Matrix.sum_apply, Matrix.zero_apply]
        exact sum_eq_zero fun k _ => by
          by_cases e : k = r₁; · subst e; simp [h]
          simp [e])]
  have hterm (r : Fin (2 * M)) : kIdx (B r) =
      if r.1 < M then kOf (.triv X E.n) else if r.1 = M then kOf E else 0 := by
    refine (kIdx_embed (f := fun a => finProdFinEquiv (r, a))
      (fun _ _ e => (Prod.mk.inj (finProdFinEquiv.injective e)).2) (hDc r) (hDi r)
      (fun _ _ _ => by simp [B, blkMat]) fun _ i j h => ?_).trans ?_
    · obtain ⟨⟨r₁, a₁⟩, rfl⟩ := finProdFinEquiv.surjective i
      obtain ⟨⟨r₂, a₂⟩, rfl⟩ := finProdFinEquiv.surjective j
      simp only [B, blkMat, symm_apply_apply]
      rw [if_neg fun e : r₁ = r ∧ r₂ = r =>
        h.elim (fun h₁ => h₁ ⟨a₁, by rw [e.1]⟩) fun h₂ => h₂ ⟨a₂, by rw [e.2]⟩]; rfl
    · rw [kIdx_fin (hDc r) (hDi r)]; split_ifs with h1 h2
      · exact congr_arg kOf (by simp [D, h1])
      · exact congr_arg kOf (by simp [D, h2])
      · exact kOf_zero_bundle fun _ => by simp [D, h1, h2]
  have htr : ∀ k, k • kOf (.triv X E.n) = kOf (.triv X (k * E.n)) := Nat.rec (by simp; rfl)
    fun k ih => by rw [succ_nsmul, ih, kOf_triv_add, Nat.succ_mul, add_comm]
  simp_rw [hterm, sum_ite]; rw [add_comm, sum_const_zero, add_zero, sum_const, sum_const,
    show (univ.filter fun r : Fin (2 * M) => r.1 < M).card = M by
      conv_rhs => rw [← card_fin M]
      exact Finset.card_bij (fun (r : Fin (2 * M)) (hr : r ∈ _) =>
        (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin M)) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ e => Fin.ext (by simpa using congr_arg Fin.val e)) fun i _ =>
          ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩,
    show ((univ.filter fun r : Fin (2 * M) => ¬r.1 < M).filter fun r => r.1 = M) =
      {⟨M, by omega⟩} by ext r; simp [Fin.ext_iff]; omega, Finset.card_singleton, one_smul, htr]
private def kPoly {d m : ℕ} (hd : 1 ≤ d)
    (cf : Fin (d + 1) → X → SqMat m) (hc : ∀ j, Continuous (cf j))
    (hu : ∀ y (z : S1), IsUnit (pEval d (cf · y) z.1)) : KGrp X :=
  kOf (cauchyBundle _ _ (continuous_linAB hc).1 (continuous_linAB hc).2 fun y z =>
    lin_isUnit hd (hu y z))
private lemma kPoly_seg [CompactSpace X] {d m : ℕ} (hd : 1 ≤ d)
    (c₀ c₁ : Fin (d + 1) → X → SqMat m) (hc₀ : ∀ j, Continuous (c₀ j))
    (hc₁ : ∀ j, Continuous (c₁ j)) (hu₀ hu₁)
    (hs : ∀ x (z : S1) (s : I), IsUnit (((1 - s.1 : ℝ) : ℂ) •
      pEval d (c₀ · x) z.1 + (s.1 : ℂ) • pEval d (c₁ · x) z.1)) :
    kPoly hd c₀ hc₀ hu₀ = kPoly hd c₁ hc₁ hu₁ := by
  let cs (j) (p : X × I) := ((1 - p.2.1 : ℝ) : ℂ) • c₀ j p.1 + (p.2.1 : ℂ) • c₁ j p.1
  have hcs (j) : Continuous (cs j) := by have := hc₀ j; have := hc₁ j; dsimp [cs]; fun_prop
  let Bs : KBundle (X × I) := cauchyBundle _ _ (continuous_linAB hcs).1 (continuous_linAB hcs).2
    fun p z => lin_isUnit hd (by
      simpa [pEval, cs, smul_add, sum_add_distrib, smul_sum, smul_comm _ (z.1 ^ _)] using
        hs p.1 z p.2)
  have he (t : I) (ct : Fin (d + 1) → X → SqMat m) (hct : ∀ j x, cs j (x, t) = ct j x)
      (hct' : ∀ j, Continuous (ct j)) (hut) :
      kOf (Bs.pullback (sliceMap X t)) = kPoly hd ct hct' hut :=
    kOf_iso (.of_perm (.refl _) fun x i j => by
      change cProj (linA (ct · x)) (linB (ct · x)) i j =
        cProj (linA (cs · (x, t))) (linB (cs · (x, t))) i j
      simp [funext (hct · x)])
  exact (he 0 c₀ (fun _ _ => by simp [cs]) hc₀ hu₀).symm.trans
    ((kOf_iso (kIso_of_hom Bs)).trans (he 1 c₁ (fun _ _ => by simp [cs]) hc₁ hu₁))
private lemma kPoly_hom [CompactSpace X] {d m : ℕ} (hd : 1 ≤ d)
    (c : Fin (d + 1) → X × I → SqMat m) (hcc : ∀ j, Continuous (c j))
    (hu : ∀ p (z : S1), IsUnit (pEval d (c · p) z.1)) (hc₀ hc₁ hu₀ hu₁) :
    kPoly hd (fun j x => c j (x, 0)) hc₀ hu₀ = kPoly hd (fun j x => c j (x, 1)) hc₁ hu₁ := by
  let Bc : KBundle (X × I) := cauchyBundle _ _ (continuous_linAB hcc).1 (continuous_linAB hcc).2
    fun p z => lin_isUnit hd (hu p z)
  have he (t : I) (hct hut) :
      kOf (Bc.pullback (sliceMap X t)) = kPoly hd (fun j x => c j (x, t)) hct hut :=
    kOf_iso (.of_perm (.refl _) fun _ _ _ => rfl)
  exact (he 0 hc₀ hu₀).symm.trans ((kOf_iso (kIso_of_hom Bc)).trans (he 1 hc₁ hu₁))
private lemma kPoly_conj_cMon {M : ℕ} (E : KBundle X) (CL CR : X → SqMat E.n)
    (hCR : Continuous CR) (uCL : ∀ x, IsUnit (CL x))
    (uCR : ∀ x, IsUnit (CR x)) (hd : 1 ≤ 2 * M) (hcM hcLc huM huL) :
    kPoly hd (cMon M E) hcM huM =
      kPoly hd (fun j x => CL x * cMon M E j x * CR x) hcLc huL := by
  have hUV (x) : (blkMat fun r s : Fin (2 * M) => if r = s then CR x else 0) *
      (blkMat fun r s => if r = s then (CR x)⁻¹ else 0) = 1 := by
    simp [blkDiag_mul, mul_inv_unit (uCR x), blkMat_one]
  refine kOf_conj_iso rfl _ _
    (cont_blkMat fun _ _ => by have := cMatInv hCR uCR; split_ifs <;> fun_prop)
    (cont_blkMat fun _ _ => by split_ifs <;> fun_prop) hUV fun x => ?_
  let UL := blkMat fun r s : Fin (2 * M) =>
    if r = s then (if r.1 + 1 < 2 * M then (CR x)⁻¹ else CL x) else 0
  let UR := blkMat fun r s : Fin (2 * M) => if r = s then CR x else 0
  have dg (F : Fin (2 * M) → Fin (2 * M) → SqMat E.n) : UL * blkMat F * UR = blkMat
      fun r s => (if r.1 + 1 < 2 * M then (CR x)⁻¹ else CL x) * F r s * CR x := by
    simp only [UL, UR, blkMat_mul]; congr 1; funext r s
    rw [sum_eq_single s (fun _ _ h => by simp [h]) (by simp), if_pos rfl,
      sum_eq_single r (fun _ _ h => by simp [h.symm]) (by simp), if_pos rfl]
  let A₀ := linA (cMon M E · x); let B₀ := linB (cMon M E · x)
  change cProj (linA fun j => CL x * cMon M E j x * CR x)
    (linB fun j => CL x * cMon M E j x * CR x) = _
  rw [show (linA fun j => CL x * cMon M E j x * CR x) = UL * A₀ * UR by
        dsimp [linA, A₀]; rw [dg]; congr 1; funext r s; split_ifs <;> simp [inv_mul_unit (uCR x)],
      show (linB fun j => CL x * cMon M E j x * CR x) = UL * B₀ * UR by
        dsimp [linB, B₀]; rw [dg]; congr 1; funext r s; split_ifs <;> simp [inv_mul_unit (uCR x)]]
  let VL := blkMat fun r s : Fin (2 * M) =>
    if r = s then (if r.1 + 1 < 2 * M then CR x else (CL x)⁻¹) else 0
  let VR := blkMat fun r s : Fin (2 * M) => if r = s then (CR x)⁻¹ else 0
  have hL : UL * VL = 1 := by
    rw [blkDiag_mul, ← blkMat_one]; congr 1; funext r s; split_ifs <;>
      simp [inv_mul_unit (uCR x), mul_inv_unit (uCL x)]
  have hu₀ (z : S1) : IsUnit (z.1 • A₀ + B₀) := lin_isUnit hd (huM x z)
  have hA0 : Continuous fun t => eCircle t • A₀ := continuous_eCircle.smul continuous_const
  have hg := cMatMul (cMatInv (hA0.add continuous_const) fun t => hu₀ (s1Of t)) hA0
  exact (congr_arg matAvg (funext fun t => by
    rw [inv_eq_right_inv (B := VR * (eCircle t • A₀ + B₀)⁻¹ * VL) (by
      rw [show eCircle t • (UL * A₀ * UR) + UL * B₀ * UR = UL * (eCircle t • A₀ + B₀) * UR by
        simp [mul_add, add_mul]]
      simp only [mul_assoc]; rw [← mul_assoc UR, hUV x, one_mul,
        ← mul_assoc (eCircle t • A₀ + B₀),
        mul_inv_unit (show IsUnit (eCircle t • A₀ + B₀) from hu₀ (s1Of t)), one_mul, hL])]
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [← mul_assoc VL, mul_eq_one_comm.mp hL, one_mul]; rfl)).trans
    ((matAvg_mul_const (cMatMul continuous_const hg) UR).trans
      (congr_arg (· * UR) (matAvg_const_mul VR hg)))
private lemma kPoly_cMon {M : ℕ} (hM : 2 ≤ M) (E : KBundle X) (hd : 1 ≤ 2 * M) (hcM huM) :
    kPoly hd (cMon M E) hcM huM = kOf E + kOf (.triv X (M * E.n)) :=
  (kOf_iso (.of_perm (.refl _) fun _ _ _ => rfl)).trans (kOf_mono_cauchy M hM E)
private lemma bottMap_inj (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    Function.Injective (bottMap X) := by
  refine (injective_iff_map_eq_zero _).mpr fun ⟨a, b⟩ h => ?_
  obtain rfl : a = 0 := by simpa [h] using (kMap_secS2_bottMap (a, b)).symm
  refine Prod.ext rfl (inductionOn b (fun ⟨P₀, Q₀⟩ hb => ?_) h)
  have hz (r) : kOf (triv X r).compl = 0 := kOf_zero_bundle fun _ => sub_self 1
  obtain ⟨P₁, Q₁, hn1, hPQk⟩ : ∃ P₁ Q₁ : KBundle X, P₁.n = Q₁.n ∧ kOf P₁ - kOf Q₁ = kMk P₀ Q₀ :=
    ⟨P₀.dsum Q₀.compl, (triv X P₀.n).compl.dsum (.triv X Q₀.n), rfl, by
      simp only [kOf_dsum, hz, zero_add, kMk_eq_sub]; linear_combination kOf_compl Q₀⟩
  rcases P₁ with ⟨n₁, pF, pC, pI⟩; rcases Q₁ with ⟨_, qF, qC, qI⟩; dsimp only at hn1; subst hn1
  let P₁ : KBundle X := ⟨n₁, pF, pC, pI⟩; let Q₁ : KBundle X := ⟨n₁, qF, qC, qI⟩
  let lG (E : KBundle X) (q : X × S1) := q.2.1 • E.P q.1 + (1 - E.P q.1)
  have hcl (E : KBundle X) : kOf (clutchBdl (lG E) (cLinG E)
      fun q => linG_unit (E.idem q.1) q.2) =
      kMap pFst (kOf E) * kMap pSnd hRed + kOf (.triv (X × S2) E.n) := by
    rw [← kClutch_eq, clutch_linear_idem, show kOf hopfBdl = 1 + hRed by simp [hRed],
      map_add, map_one, mul_add, mul_one, add_right_comm, ← map_add, kOf_compl, kMap_kOf,
      add_comm]
  obtain ⟨k, hk⟩ := kOf_eq_iff.mp <| show kOf (clutchBdl (lG P₁) (cLinG P₁) fun q =>
      linG_unit (P₁.idem q.1) q.2) = kOf (clutchBdl (lG Q₁) (cLinG Q₁)
      fun q => linG_unit (Q₁.idem q.1) q.2) by
    rw [hcl, hcl]; refine congr_arg (· + _) (eq_of_sub_eq_zero ?_)
    rw [← sub_mul, ← map_sub, hPQk]
    simpa [bottMap, kMk] using hb
  let tk := (triv X k).compl; let P₂ := P₁.dsum tk; let Q₂ := Q₁.dsum tk
  have hst (E : KBundle X) : KIso ((clutchBdl (lG E) (cLinG E)
      fun q => linG_unit (E.idem q.1) q.2).dsum (.triv _ k))
      (clutchBdl (lG (E.dsum tk)) (cLinG _) fun q => linG_unit ((E.dsum tk).idem q.1)
        q.2) :=
    ((KIso.refl _).dsum clutch_one_iso.symm).trans ((clutch_dsum ..).trans (.of_perm (.refl _)
      fun p i j => congr_fun (congr_fun (congr_arg (clutchMat · p) (funext fun _ => ext fun a b =>
        by obtain ⟨_ | _, rfl⟩ := finSumFinEquiv.surjective a <;>
             obtain ⟨_ | _, rfl⟩ := finSumFinEquiv.surjective b <;>
             simp [lG, tk, mRectSum, one_apply, Fin.ext_iff] <;> omega).symm) i) j))
  obtain ⟨CL, CR, H, hCL, hCR, hHc, uCL, uCR, uH, hH0, hH1⟩ := clu_iso_hom
    (cLinG P₂) (cLinG Q₂) _ _ ((hst P₁).symm.trans (hk.trans (hst Q₁)))
  obtain ⟨M, c, hM, hcc, hsu⟩ := laurent_gl hHc uH; have hd : 1 ≤ 2 * M := by omega
  have hcM (E : KBundle X) (j) : Continuous (cMon M E j) := by
    unfold cMon; split_ifs <;> first | exact E.compl.cont | exact E.cont | exact continuous_const
  have huM (E : KBundle X) (x) (z : S1) : IsUnit (pEval (2 * M) (cMon M E · x) z.1) :=
    (pEval_cMon hM E x z).symm ▸ zpow_mul_unit M z (linG_unit (E.idem x) z)
  let cL (j x) := CL x * cMon M P₂ j x * CR x
  have hpL (x z) : pEval (2 * M) (cL · x) z.1 = z.1 ^ M • H ((x, 0), z) := by
    rw [hH0, ← smul_mul_assoc, ← mul_smul_comm (z.1 ^ M) (CL x)]; dsimp [lG]
    simp [← pEval_cMon hM P₂ x z, pEval, cL, mul_sum, sum_mul]
  have hcLc (j) := cMatMul (cMatMul hCL (hcM P₂ j)) hCR
  have huL (x) (z : S1) : IsUnit (pEval (2 * M) (cL · x) z.1) := by
    rw [hpL]; simpa using hsu (x, 0) z 0
  have hc0 (j) : Continuous fun x => c j (x, 0) :=
    (hcc j).comp (continuous_id.prodMk continuous_const)
  have hc1 (j) : Continuous fun x => c j (x, 1) :=
    (hcc j).comp (continuous_id.prodMk continuous_const)
  have hu0 (x) (z : S1) : IsUnit (pEval (2 * M) (c · (x, 0)) z.1) := by simpa using hsu (x, 0) z 1
  have hu1 (x) (z : S1) : IsUnit (pEval (2 * M) (c · (x, 1)) z.1) := by simpa using hsu (x, 1) z 1
  have hPQ : kOf P₂ = kOf Q₂ := add_right_cancel <|
    (kPoly_cMon hM P₂ hd (hcM P₂) (huM P₂)).symm.trans <|
      (kPoly_conj_cMon P₂ CL CR hCR uCL uCR hd (hcM P₂) hcLc (huM P₂) huL).trans <|
      (kPoly_seg hd cL (fun j x => c j (x, 0)) hcLc hc0 huL hu0
        fun x z s => hpL x z ▸ hsu (x, 0) z s).trans <|
      (kPoly_hom hd c hcc (fun p z => by simpa using hsu p z 1) hc0 hc1 hu0 hu1).trans <|
      (kPoly_seg hd (cMon M Q₂) (fun j x => c j (x, 1)) (hcM Q₂) hc1 (huM Q₂) hu1
        fun x z s => ((congr_arg (z.1 ^ M • ·) (hH1 x z)).trans (pEval_cMon hM Q₂ x z).symm) ▸
          hsu (x, 1) z s).symm.trans (kPoly_cMon hM Q₂ hd (hcM Q₂) (huM Q₂))
  simp only [P₂, Q₂, tk, kOf_dsum, hz, add_zero] at hPQ
  exact hPQk.symm.trans (sub_eq_zero.mpr hPQ)

/-! ### Smash Product, Relative Product-Smash Exactness, and Reduced Bott Periodicity -/

private def wSet (x₀ : X) (y₀ : Y) : Set (X × Y) := {x₀} ×ˢ Set.univ ∪ Set.univ ×ˢ {y₀}

omit [TopologicalSpace X] [TopologicalSpace Y] in
private lemma mem_wedge_iff {x₀ : X} {y₀ : Y} {p : X × Y} : p ∈ wSet x₀ y₀ ↔ p.1 = x₀ ∨ p.2 =
    y₀ := by simp [wSet]
private lemma isClosed_wedge [T1Space X] [T1Space Y] (x₀ : X) (y₀ : Y) : IsClosed (wSet x₀
    y₀) := (isClosed_singleton.prod isClosed_univ).union (isClosed_univ.prod isClosed_singleton)
private abbrev Smash (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X) (y₀ : Y) : Type
    := ColPt (X × Y) (wSet x₀ y₀)
private instance [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] (x₀ : X) (y₀ : Y) :
    T2Space (Smash X Y x₀ y₀) := t2_collapsePt (isClosed_wedge x₀ y₀)
private def smBase (x₀ : X) (y₀ : Y) : Smash X Y x₀ y₀ := cBase (X × Y) (wSet x₀ y₀)
private def smMap (x₀ : X) (y₀ : Y) : C(X × Y, Smash X Y x₀ y₀) :=
  cMap (X × Y) (wSet x₀ y₀)
private lemma smMap_mem {x₀ : X} {y₀ : Y} {p : X × Y} (hp : p.1 = x₀ ∨ p.2 = y₀) : smMap x₀ y₀
    p = smBase x₀ y₀ := cMap_in (mem_wedge_iff.mpr hp)
private def smMap2 {X₁ X₂ Y₁ Y₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] {x₁ : X₁} {x₂ : X₂} {y₁ : Y₁} {y₂ : Y₂} (f : C(X₁,
    X₂)) (g : C(Y₁, Y₂)) (hf : f x₁ = x₂) (hg : g y₁ = y₂) : C(Smash X₁ Y₁ x₁ y₁, Smash X₂ Y₂ x₂ y₂)
    := cLift ((smMap x₂ y₂).comp (f.prodMap g)) (smBase x₂ y₂) fun _ h =>
    smMap_mem ((mem_wedge_iff.mp h).imp (fun e => (congr_arg f e).trans hf)
      fun e => (congr_arg g e).trans hg)
private def prodSmashBridge [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space X] [T2Space
    Y] [T2Space Z] (x₀ : X) (y₀ : Y) (z₀ : Z) :
    C(X × Smash Y Z y₀ z₀, ColPt _ (cMap (X × (Y × Z)) {p | p.2.1 = y₀} ''
      {p | p.2.2 = z₀})) := by
  let qA := cMap (X × (Y × Z)) {p | p.2.1 = y₀}; let B := qA '' {p | p.2.2 = z₀}
  have hS (x : X) {yz : Y × Z} (hw : yz ∈ wSet y₀ z₀) : qA (x, yz) ∈ B :=
    (mem_wedge_iff.mp hw).elim (fun h1 => ⟨(x₀, y₀, z₀), rfl, (cMap_in (A := {p : X × (Y
      × Z) | p.2.1 = y₀}) rfl).trans
        (cMap_in (A := {p : X × (Y × Z) | p.2.1 = y₀}) h1).symm⟩)
      fun h2 => ⟨(x, yz), h2, rfl⟩
  have : T2Space (Quotient (cSetoid (Y × Z) (wSet y₀ z₀))) :=
    t2_collapsePt (isClosed_wedge y₀ z₀)
  have hpqc : Continuous (Prod.map (@id X)
      (Quotient.mk (cSetoid (Y × Z) (wSet y₀ z₀)))) :=
    continuous_id.prodMap continuous_quot_mk
  exact ⟨fun ⟨x, s⟩ => Quotient.liftOn s
      (Sum.rec (fun yz => cMap _ B (qA (x, yz))) fun _ => cBase _ B) fun _ _ hab => by
        rcases hab with rfl | ⟨⟨_, hw, rfl⟩ | rfl, ⟨_, hw', rfl⟩ | rfl⟩
        exacts [rfl, (cMap_in (hS x hw)).trans (cMap_in (hS x hw')).symm,
          cMap_in (hS x hw), (cMap_in (hS x hw')).symm, rfl],
    (hpqc.isClosedMap.isQuotientMap hpqc fun ⟨x, s⟩ =>
      let ⟨o, ho⟩ := Quotient.exists_rep s; ⟨(x, o), Prod.ext rfl ho⟩).continuous_iff.mpr <|
      ((((cMap _ B).2.comp qA.2).sumElim continuous_const).comp
        (@Homeomorph.prodSumDistrib X (Y × Z) Unit).continuous).congr fun ⟨_, o⟩ => by
          cases o <;> rfl⟩
private lemma kMap_prod_smash_inj [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space X]
    [T2Space Y] [T2Space Z] (x₀ : X) (y₀ : Y) (z₀ : Z) {w : KGrp (X × Smash Y Z y₀ z₀)} (hw0 :
    kMap ⟨(·, smBase y₀ z₀), by fun_prop⟩ w = 0) (hwp : kMap ((ContinuousMap.id X).prodMap
    (smMap y₀ z₀)) w = 0) : w = 0 := by
  let A₀ : Set (X × Smash Y Z y₀ z₀) := {p | p.2 = smBase y₀ z₀}
  obtain ⟨u, hu, rfl⟩ := (exact_col (isClosed_eq continuous_snd continuous_const) w).mp <| by
    rw [show inMap A₀ = (⟨(·, smBase y₀ z₀), by fun_prop⟩ : C(_, _)).comp ⟨(·.1.1),
      by fun_prop⟩ from ContinuousMap.ext fun a => Prod.ext rfl a.2, ← kMap_comp, hw0, map_zero]
  let qA := cMap (X × (Y × Z)) {p | p.2.1 = y₀}
  let B := qA '' {p | p.2.2 = z₀}; have hbB : cBase _ _ ∈ B :=
    ⟨(x₀, y₀, z₀), rfl, cMap_in rfl⟩
  obtain ⟨toS, htoSm, htoSb⟩ : ∃ toS : C(ColPt _ B, ColPt _ A₀), (∀ p, toS (cMap _
    B (qA p)) = cMap _ A₀ (p.1, smMap y₀ z₀ p.2)) ∧ toS (cBase _ B) = cBase
    _ A₀ := ⟨cLift (cLift ((cMap _ A₀).comp ((ContinuousMap.id X).prodMap
    (smMap y₀ z₀))) (cBase _ A₀) fun _ h => cMap_in (smMap_mem (.inl h)))
    (cBase _ A₀)
      (by rintro _ ⟨_, h, rfl⟩; exact cMap_in (smMap_mem (.inr h))), fun _ => rfl, rfl⟩
  have hu2 := kMap_kRed toS htoSb hu
  have h0 : kMap toS u = 0 := kMap_col_inj
    (cLift (qA.comp ⟨fun p => (p.1, p.2.1, z₀), by fun_prop⟩) (cBase _ _)
      fun _ (h : _ = y₀) => cMap_in h)
    (ind (Sum.rec (fun p => ⟨(p.1, p.2.1, z₀), rfl, rfl⟩) fun _ => hbB))
    (by rintro _ ⟨_, rfl, rfl⟩; rfl) hu2 <|
    kMap_col_inj ⟨fun p => (p.1, y₀, p.2.2), by fun_prop⟩ (fun _ => rfl)
      (fun _ h => Prod.ext rfl (Prod.ext h.symm rfl)) (kMap_kRed _ (cMap_in hbB) hu2)
      (by rw [kMap_comp, kMap_comp, show toS.comp ((cMap _ B).comp qA) = (cMap _
            A₀).comp ((ContinuousMap.id X).prodMap (smMap y₀ z₀))
            from ContinuousMap.ext htoSm]; rwa [kMap_comp] at hwp)
  have hu0 : u = 0 := by
    let br := cLift (A := A₀) (prodSmashBridge x₀ y₀ z₀) (cBase _ B)
      fun p (h : p.2 = smBase y₀ z₀) => by
        change prodSmashBridge x₀ y₀ z₀ (p.1, p.2) = _; rw [h]; rfl
    rw [← kMap_id _ u, show ContinuousMap.id (ColPt _ A₀) = toS.comp br from ContinuousMap.ext
      (ind (Sum.rec (fun ⟨x, s⟩ => inductionOn s (Sum.rec (fun p => (htoSm (x,
      p)).symm) fun _ =>
          (cMap_in (A := A₀) rfl).trans htoSb.symm))
        fun _ => htoSb.symm)), ← kMap_comp, h0, map_zero]
  rw [hu0, map_zero]
private lemma kGroup_prod_smash_lift [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space X]
    [T2Space Y] [T2Space Z] (x₀ : X) (y₀ : Y) (z₀ : Z) {w : KGrp (X × (Y × Z))} (hy : kMap ⟨fun p
    : X × Z => (p.1, y₀, p.2), by fun_prop⟩ w = 0) (hz : kMap ⟨fun p : X × Y => (p.1, p.2, z₀), by
    fun_prop⟩ w = 0) : ∃ u : KGrp (X × Smash Y Z y₀ z₀),
      kMap ⟨(·, smBase y₀ z₀), by fun_prop⟩ u = 0 ∧
      kMap ((ContinuousMap.id X).prodMap (smMap y₀ z₀)) u = w := by
  let A : Set (X × (Y × Z)) := {p | p.2.1 = y₀}
  have hAc : IsClosed A := isClosed_eq (by fun_prop) continuous_const
  have := t2_collapsePt hAc
  obtain ⟨v, hv, rfl⟩ := (exact_col hAc w).mp <| by
    rw [show inMap A = (⟨fun p : X × Z => (p.1, y₀, p.2), by fun_prop⟩ : C(_, _)).comp
      ⟨fun a : A => (a.1.1, a.1.2.2), by fun_prop⟩ from ContinuousMap.ext fun ⟨_, h⟩ => Prod.ext rfl
        (Prod.ext h rfl), ← kMap_comp, hy, map_zero]
  let qA := cMap (X × (Y × Z)) A; let B := qA '' {p | p.2.2 = z₀}
  have hBc : IsClosed B :=
    ((isClosed_eq (by fun_prop) continuous_const).isCompact.image qA.2).isClosed
  have := isCompact_iff_compactSpace.mp hBc.isCompact; let Ay : Set (X × Y) := {p | p.2 = y₀}
  let b0 : B := ⟨cBase _ A, (x₀, y₀, z₀), rfl, cMap_in rfl⟩
  obtain ⟨eB, heBp, heBm⟩ : ∃ eB : ColPt (X × Y) Ay ≃ₜ B, eB (cBase _ Ay) = b0 ∧ ∀ p : X
    × Y, (eB (cMap _ Ay p)).1 = qA (p.1, p.2, z₀) := ⟨collapseHomeo (isClosed_eq
    continuous_snd continuous_const)
      ⟨fun p => ⟨qA (p.1, p.2, z₀), _, rfl, rfl⟩, (qA.2.comp (by fun_prop)).subtype_mk _⟩ b0
      (fun _ => Subtype.ext_iff.trans cEq_iff)
      (fun ⟨_, ⟨x, y, _⟩, h, rfl⟩ _ => ⟨(x, y), Subtype.ext (congr_arg qA (by rw [← h]))⟩)
      (fun _ _ h1 he => by
        rcases Quotient.exact (congr_arg Subtype.val he) with h | ⟨⟨_, hm, h⟩ | h, _⟩
        · obtain ⟨e0, e12⟩ := Prod.mk.inj (Sum.inl.inj h); exact Prod.ext e0 (Prod.mk.inj e12).1
        · cases h; exact (h1 hm).elim
        · cases h), rfl, fun _ => rfl⟩
  obtain ⟨u₀, hu₀, rfl⟩ := (exact_col hBc v).mp <| (kMap_homeo_zero eB).mp <|
    kMap_col_inj ⟨fun p : X × Y => (p.1, y₀), by fun_prop⟩ (fun _ => rfl)
      (fun _ h => Prod.ext rfl h.symm)
      (kMap_kRed (toCM eB) heBp (kMap_kRed (inMap B) rfl hv))
      (by rwa [kMap_comp, kMap_comp, show (inMap B).comp ((toCM eB).comp
        (cMap _ Ay)) = qA.comp ⟨fun p : X × Y => (p.1, p.2, z₀), by fun_prop⟩ from
          ContinuousMap.ext heBm, ← kMap_comp])
  exact ⟨kMap (prodSmashBridge x₀ y₀ z₀) u₀, (kMap_comp ..).trans (kMap_const0 _ (fun _ =>
    rfl) hu₀),
    by rw [kMap_comp, kMap_comp]; rfl⟩
private lemma kMap_smMap_inj [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] (x₀
    : X) (y₀ : Y) {w : KGrp (Smash X Y x₀ y₀)} (hw : w ∈ KRed (Smash X Y x₀ y₀) (smBase x₀ y₀))
    (h0 : kMap (smMap x₀ y₀) w = 0) : w = 0 := by
  have := kMap_prod_smash_inj () x₀ y₀ (w := kMap pSnd w)
    ((kMap_comp ..).trans (kMap_const0 _ (fun _ => rfl) hw))
    (by rw [kMap_comp, show pSnd.comp _ = (smMap x₀ y₀).comp
      pSnd from rfl, ← kMap_comp, h0, map_zero])
  let j : C(Smash X Y x₀ y₀, Unit × Smash X Y x₀ y₀) :=
    ⟨((), ·), continuous_const.prodMk continuous_id⟩
  simpa [kMap_comp, show pSnd.comp j = .id _ from rfl, kMap_id] using congr_arg (kMap j) this
private lemma kGroup_smash_lift [CompactSpace Y] [CompactSpace Z] [T2Space Y] [T2Space Z] (y₀ : Y)
    (z₀ : Z) {w : KGrp (Y × Z)} (hy : kMap ⟨(y₀, ·), by fun_prop⟩ w = 0) (hz : kMap ⟨(·, z₀), by
    fun_prop⟩ w = 0) : ∃ u ∈ KRed (Smash Y Z y₀ z₀) (smBase y₀ z₀), kMap (smMap y₀ z₀) u = w
    := by
  obtain ⟨u, hu0, huw⟩ := kGroup_prod_smash_lift () y₀ z₀ (w := kMap pSnd w)
    (by rw [kMap_comp]; exact (kMap_comp ⟨(y₀, ·), by fun_prop⟩ pSnd w
      ).symm.trans (by simp [hy]))
    (by rw [kMap_comp]; exact (kMap_comp ⟨(·, z₀), by fun_prop⟩ pSnd w
      ).symm.trans (by simp [hz]))
  let j : C(Smash Y Z y₀ z₀, Unit × Smash Y Z y₀ z₀) :=
    ⟨((), ·), continuous_const.prodMk continuous_id⟩
  refine ⟨kMap j u, by
    change kUnitEquiv (kMap _ (kMap j u)) = 0
    rw [kMap_comp, show j.comp (.const Unit (smBase y₀ z₀)) =
      ⟨(·, smBase y₀ z₀), by fun_prop⟩ from rfl, hu0, map_zero], ?_⟩
  have h1 := congr_arg (kMap ⟨((), ·), continuous_const.prodMk continuous_id⟩) huw
  rwa [kMap_comp, kMap_comp, show ((ContinuousMap.id Unit).prodMap (smMap y₀ z₀)).comp _ = j.comp
    (smMap y₀ z₀) from rfl, ← kMap_comp, show pSnd.comp _ = .id _ from rfl, kMap_id] at h1
private lemma ex_smash_prod [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] {x₀ : X}
    {y₀ : Y} {u : KGrp X} {v : KGrp Y} (hu : u ∈ KRed X x₀) (hv : v ∈ KRed Y y₀) : ∃ w ∈ KRed
    (Smash X Y x₀ y₀) (smBase x₀ y₀), kMap (smMap x₀ y₀) w = kMap pFst u * kMap pSnd v :=
  kGroup_smash_lift x₀ y₀
    (by simp only [map_mul, kMap_comp]
        rw [kMap_const0 _ (fun _ : Y => rfl) hu, zero_mul])
    (by simp only [map_mul, kMap_comp]
        rw [kMap_const0 _ (fun _ : X => rfl) hv, mul_zero])
private lemma kMul_zero_of_cover [CompactSpace Z] [T2Space Z] {A B : Set Z} (hA : IsClosed A) (hB
    : IsClosed B) (hcov : A ∪ B = univ) {u v : KGrp Z} (hu : kMap (inMap A) u = 0) (hv : kMap
    (inMap B) v = 0) : u * v = 0 := by
  have := t2_collapsePt hA; have := t2_collapsePt hB
  obtain ⟨u', hu', rfl⟩ := (exact_col hA u).mp hu
  obtain ⟨v', hv', rfl⟩ := (exact_col hB v).mp hv
  obtain ⟨w, hw, hws⟩ := ex_smash_prod hu' hv'
  let q : C(Z, _) := ⟨fun z => (cMap Z A z, cMap Z B z), by fun_prop⟩
  have hq : kMap ((smMap _ _).comp q) w =
      kMap (cMap Z A) u' * kMap (cMap Z B) v' := by
    have h := congr_arg (kMap q) hws; simp only [map_mul, kMap_comp] at h; exact h
  exact hq.symm.trans <| kMap_const0 _ (fun z => (eq_univ_iff_forall.mp hcov z).elim
    (fun h => smMap_mem (.inl (cMap_in h)))
    fun h => smMap_mem (.inr (cMap_in h))) hw
private lemma hopfRed_sq : hRed * hRed = 0 := by
  have h0 (S : Set S2) (hS : IsClosed S) (pt : S2) (sg : ℝ) (hsg : sg ^ 2 = 1)
      (hf : ∀ s : S, 0 ≤ sg * s.1.1.2) (hpt : pt.1 = (0, sg)) : kMap (inMap S) hRed = 0 := by
    have := isCompact_iff_compactSpace.mp hS.isCompact
    exact (kMap_of_hom (s2_hemi_homotopic (inMap S) sg hsg hf pt hpt) _).trans
      (kMap_const0 _ (fun _ => rfl)
        ((congr_arg kUnitEquiv (hopfRed_pt (by simp [hpt]))).trans (map_zero _)))
  have hc2 : Continuous fun p : S2 => p.1.2 := continuous_snd.comp continuous_subtype_val
  exact kMul_zero_of_cover (isClosed_le continuous_const hc2) (isClosed_le hc2 continuous_const)
    (eq_univ_of_forall fun p => le_total 0 p.1.2)
    (h0 _ (isClosed_le continuous_const hc2) s2North 1 (by norm_num)
      (fun s => by linarith [show (0 : ℝ) ≤ s.1.1.2 from s.2]) rfl)
    (h0 _ (isClosed_le hc2 continuous_const) s2Pt (-1) (by norm_num)
      (fun s => by linarith [show s.1.1.2 ≤ 0 from s.2]) rfl)
private def bottSm [CompactSpace X] [T2Space X] (x₀ : X) : KRed X x₀ ≃+ KRed (Smash X S2 x₀
    s2Pt) (smBase x₀ s2Pt) :=
  let fn (b : KRed X x₀) : KRed (Smash X S2 x₀ s2Pt) (smBase x₀ s2Pt) :=
    ⟨_, (ex_smash_prod b.2 hopfRed_mem_kRed).choose_spec.1⟩
  have hsp (b) : kMap (smMap x₀ s2Pt) (fn b).1 = kMap pFst b.1 * kMap pSnd hRed :=
    (ex_smash_prod b.2 hopfRed_mem_kRed).choose_spec.2
  AddEquiv.ofBijective (AddMonoidHom.mk' fn fun a b => Subtype.ext <| sub_eq_zero.mp <|
      kMap_smMap_inj x₀ s2Pt (Submodule.sub_mem _ (fn _).2
        (Submodule.add_mem _ (fn a).2 (fn b).2)) (by simp [hsp, add_mul]))
    ⟨fun a b h => Subtype.ext <| congr_arg Prod.snd <| bottMap_inj X
      (show bottMap X (0, a.1) = bottMap X (0, b.1) by
        simpa [bottMap, hsp] using congr_arg (kMap (smMap x₀ s2Pt) ·.1) h),
     fun w => by
      obtain ⟨⟨a, b⟩, hab⟩ := bottMap_surj X (kMap (smMap x₀ s2Pt) w.1)
      obtain rfl : a = 0 := (kMap_secS2_bottMap (a, b)).symm.trans <| hab ▸ (kMap_comp ..).trans
        (kMap_const0 ((smMap x₀ s2Pt).comp (secS2 X)) (fun _ => smMap_mem (.inr
        rfl)) w.2)
      have hb : b ∈ KRed X x₀ := by
        let j0 : C(Unit × S2, X × S2) := ⟨fun q => (x₀, q.2), by fun_prop⟩
        have hU : bottMap Unit (0, kMap (.const Unit x₀) b) = bottMap Unit 0 := by
          simpa [bottMap, kMap_comp, show pFst.comp j0 = .const _ x₀ from rfl,
            show pSnd.comp j0 = pSnd from rfl] using (hab ▸ (kMap_comp ..).trans
              (kMap_const0
            ((smMap x₀ s2Pt).comp j0) (fun _ => smMap_mem (.inl rfl)) w.2) :
              kMap j0 (bottMap X (0, b)) = 0)
        exact (congr_arg kUnitEquiv (congr_arg Prod.snd (bottMap_inj Unit hU))).trans
          (map_zero _)
      exact ⟨⟨b, hb⟩, Subtype.ext <| sub_eq_zero.mp <| kMap_smMap_inj x₀ s2Pt
        (Submodule.sub_mem _ (fn _).2 w.2) (by
          rw [map_sub]; change kMap _ (fn ⟨b, hb⟩).1 - _ = 0; simp [hsp, ← hab, bottMap])⟩⟩
private lemma bottSmash_spec [CompactSpace X] [T2Space X] (x₀ : X) (b : KRed X x₀) : kMap (smMap
    x₀ s2Pt) (bottSm x₀ b).1 = kMap pFst b.1 * kMap pSnd hRed :=
  (ex_smash_prod b.2 hopfRed_mem_kRed).choose_spec.2
private lemma psiP_mem_kRed (a : ℕ) [Fact a.Prime] {x₀ : X} {b : KGrp X} (hb : b ∈ KRed X x₀) :
    psiP a b ∈ KRed X x₀ := by
  change kUnitEquiv (kMap _ _) = 0
  rw [← psiP_nat, kMap_const0 _ (fun _ => rfl) hb]; simp
private lemma psiP_bottSm (a : ℕ) [Fact a.Prime] [CompactSpace X] [T2Space X] (x₀ : X) (b : KRed
    X x₀) : psiP a (bottSm x₀ b).1 = (a : ℤ) • (bottSm x₀ ⟨psiP a b.1, psiP_mem_kRed a b.2⟩).1
    := sub_eq_zero.mp <| kMap_smMap_inj x₀ s2Pt (Submodule.sub_mem _ (psiP_mem_kRed a
    (bottSm x₀ b).2) (zsmul_mem (bottSm x₀ _).2 a)) <|
    by
    have hL : kOf (hopfBdl.pullback (pSnd (X := X))) = 1 + kMap pSnd hRed := by
      simp [hRed, kMap_kOf]
    refine (map_sub (kMap (smMap x₀ s2Pt)) _ _).trans ?_
    rw [← psiP_nat, bottSmash_spec, show kMap pSnd hRed = _ - 1 from eq_sub_of_add_eq'
      hL.symm, mul_sub, mul_one, map_sub, psiP_rank1 a _ (hopfBdl.pullback pSnd) (fun p a₁
        a₂ b₁ b₂ => by
        fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
          simp only [KBundle.pullback, hopfBdl, hopfMat, pSnd, ContinuousMap.coe_mk,
            Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, of_apply, cons_val_zero, cons_val_one,
            smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one] <;>
          first | ring1 | linear_combination (1 / 4 : ℂ) * s2_mul_conj p.2
                | linear_combination -(1 / 4 : ℂ) * s2_mul_conj p.2),
      ← mul_sub_one, hL, ← map_one (kMap pSnd), ← map_add, ← map_pow, ← map_sub,
      show (1 + hRed) ^ a - 1 = (a : ℤ) • hRed by
        have h : ∀ k : ℕ, (1 + hRed) ^ k = 1 + (k : ℤ) • hRed := Nat.rec (by simp)
          fun k ih => by
            rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, hopfRed_sq,
              smul_zero, add_zero, Nat.cast_succ, add_smul, one_smul, add_assoc]
        exact (eq_sub_of_add_eq' (h a).symm).symm, map_zsmul (kMap pSnd), psiP_nat,
      map_zsmul (kMap (smMap x₀ s2Pt)), bottSmash_spec, mul_smul_comm, sub_self]
private lemma conj_bottSm [CompactSpace X] [T2Space X] (x₀ : X) (b : KRed X x₀) : kMap
    (smMap2 (.id X) conjS2 rfl conjS2_base) (bottSm x₀ b).1 = -(bottSm x₀ b).1 :=
  eq_neg_of_add_eq_zero_left <| kMap_smMap_inj x₀ s2Pt
    (Submodule.add_mem _ (kMap_kRed _ rfl (bottSm x₀ b).2) (bottSm x₀ b).2) <| by
      refine (map_add (kMap (smMap x₀ s2Pt)) _ _).trans ?_
      refine (congr_arg (· + _) (kMap_comp (smMap2 (.id X) conjS2 rfl conjS2_base) (smMap
        x₀ s2Pt) _)).trans ?_
      change kMap ((smMap x₀ s2Pt).comp ((ContinuousMap.id X).prodMap conjS2)) _ + _ = 0
      rw [← kMap_comp, bottSmash_spec, map_mul, kMap_comp, kMap_comp, show pFst.comp _ = pFst
        from rfl, show pSnd.comp _ = conjS2.comp pSnd from rfl, ← kMap_comp,
        kMap_conjS2_hopfRed, map_neg, mul_neg, neg_add_cancel]

end

/-! ## Section 4: Sphere `K`-Theory, `K`-Degree, and the Adams--Atiyah Hopf Invariant One Theorem -/

noncomputable section
open Quotient (inductionOn inductionOn₂ sound ind)
open scoped unitInterval
open KBundle (triv dsum tmul)
open Equiv (symm_apply_apply apply_symm_apply)
open ContinuousMap (ext coe_mk comp_apply id_apply coe_comp)
open Finset (sum_congr sum_mul mul_sum sum_div sum_nonneg sum_add_distrib sum_eq_zero single_le_sum
  sum_neg_distrib)
open Real (sqrt sq_sqrt sqrt_pos sqrt_nonneg sqrt_sq pi sin cos norm_eq_abs norm_of_nonneg)

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private abbrev ptMap (x : X) : C(Unit, X) := .const Unit x
private lemma piLp_continuousAt_iff {n : ℕ} {f : X → EuclideanSpace ℝ (Fin n)} {x : X} :
    ContinuousAt f x ↔ ∀ i : Fin n, ContinuousAt (f · i) x :=
  (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isInducing.continuousAt_iff.trans continuousAt_pi
private lemma continuous_ite_closed {A B : Set X} [DecidablePred (· ∈ A)] (hA : IsClosed A) (hB :
    IsClosed B) (hcov : ∀ x, x ∈ A ∨ x ∈ B) {f g : X → Y} (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ x ∈ A, x ∈ B → f x = g x) : Continuous fun x => if x ∈ A then f x else g x :=
  continuous_iff_isClosed.mpr fun F hF => by
    convert (hA.inter (hF.preimage hf)).union (hB.inter (hF.preimage hg)) using 1; ext x
    by_cases hx : x ∈ A
    · simp only [Set.mem_preimage, hx, ↓reduceIte, Set.mem_union, Set.mem_inter_iff, true_and]
      exact ⟨.inl, fun h => h.elim id fun ⟨hb, hgF⟩ => (heq x hx hb).symm ▸ hgF⟩
    · simp [hx, (hcov x).resolve_left hx]
private lemma cont_dite_le {r : X → ℝ} (hr : Continuous r) {c : ℝ} (f : {x // c ≤ r x} → Y)
    (hf : Continuous f) (g : X → Y) (hg : Continuous g) (heq : ∀ x (h : c ≤ r x), r x = c → f ⟨x, h⟩
    = g x) : Continuous fun x => if h : c ≤ r x then f ⟨x, h⟩ else g x :=
  continuous_iff_isClosed.mpr fun F hF => by
    suffices hs : (fun x => if h : c ≤ r x then f ⟨x, h⟩ else g x) ⁻¹' F =
        Subtype.val '' (f ⁻¹' F) ∪ {x | r x ≤ c} ∩ g ⁻¹' F by
      rw [hs]; exact ((isClosed_le continuous_const hr).isClosedEmbedding_subtypeVal.isClosedMap _
        (hF.preimage hf)).union ((isClosed_le hr continuous_const).inter (hF.preimage hg))
    ext x; by_cases h : c ≤ r x
    · refine ⟨fun hx => .inl ⟨⟨x, h⟩, by simpa [h] using hx, rfl⟩, fun hx => hx.elim
        (fun ⟨a, ha, e⟩ => by subst e; simpa [h] using ha) ?_⟩
      rintro ⟨h2, hgF⟩; simpa [h, heq x h (le_antisymm h2 h)] using hgF
    · refine ⟨fun hx => .inr ⟨le_of_not_ge h, by simpa [h] using hx⟩, fun hx => hx.elim
        (fun ⟨a, _, e⟩ => (h (e ▸ a.2)).elim) fun ⟨_, hgF⟩ => by simpa [h] using hgF⟩
private lemma kMap_hom {X Y : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : C(X × I, Y)) (h0 : ∀ x, H (x, 0) = f x) (h1 : ∀ x, H (x, 1) = g x) (a :
    KGrp Y) : kMap f a = kMap g a := kMap_of_hom ⟨H, h0, h1⟩ a
private lemma mem_kRed_pt (x₀ : X) (a : KGrp X) : a ∈ KRed X x₀ ↔ kMap (ptMap x₀) a = 0 :=
  ⟨fun h => kMap_const0 (ptMap x₀) (fun _ => rfl) h, fun h => (mem_kRed_iff x₀ a).mpr
   ((congr_arg kUnitEquiv h).trans (map_zero _))⟩

section
open Finset

private lemma gl_path_to_one {n : ℕ} {M : SqMat n} (hM : IsUnit M) : ∃ γ : C(I, SqMat n), γ 0 = 1 ∧
    γ 1 = M ∧ ∀ t, IsUnit (γ t) := by
  classical
  let P : Polynomial ℂ := (((1 - Polynomial.X : Polynomial ℂ) •
    (1 : Matrix (Fin n) (Fin n) (Polynomial ℂ))) + (Polynomial.X : Polynomial ℂ) • M.map
      Polynomial.C).det
  have hev (z : ℂ) : P.eval z = ((1 - z) • 1 + z • M).det :=
    ((Polynomial.evalRingHom z).map_det _).trans <| congr_arg Matrix.det <|
      Matrix.ext fun i j => by by_cases h : i = j <;> simp [h] <;> ring
  have hP0 : P ≠ 0 := fun h => one_ne_zero (α := ℂ) (by simpa [h] using (hev 0).symm)
  let bad : Finset ℝ := P.roots.toFinset.image fun w => w.im / (w.re * (1 - w.re))
  obtain ⟨k, hk⟩ := exists_nat_gt (∑ x ∈ bad, |x|)
  let c (t : I) : ℂ := t.1 + .I * k * t.1 * (1 - t.1); have : Continuous c := by fun_prop
  refine ⟨⟨fun t => (1 - c t) • 1 + c t • M, by fun_prop⟩, by simp [c], by simp [c], fun t =>
    (Matrix.isUnit_iff_isUnit_det _).mpr <| isUnit_iff_ne_zero.mpr fun hd => ?_⟩
  by_cases h0 : (t.1 : ℝ) = 0; · simp [c, h0] at hd
  by_cases h1 : (t.1 : ℝ) = 1
  · exact ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero (by simpa [c, h1] using hd)
  refine hk.not_ge <| (le_abs_self (k : ℝ)).trans <| single_le_sum (fun _ _ => abs_nonneg _) <|
    mem_image.mpr ⟨c t, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hP0).mpr (Polynomial.IsRoot.def.mpr (by rwa [hev]))),
      by rw [show (c t).re = t.1 by simp [c, mul_assoc],
           show (c t).im = k * (t.1 * (1 - t.1)) by simp [c]; ring,
           mul_div_cancel_right₀ _ (mul_ne_zero h0 (sub_ne_zero.mpr (Ne.symm h1)))]⟩
private lemma kRed_s1_eq_zero {u : KGrp S1} (hu : u ∈ KRed S1 (s1Of 0)) : u = 0 := by
  obtain ⟨E₀, s, rfl⟩ := kGroup_eq_kOf_sub_triv u
  obtain ⟨k₀, hk0⟩ := kOf_eq_iff.mp (sub_eq_zero.mp (by rwa [mem_kRed_pt, map_sub] at hu))
  let E := E₀.dsum (.triv S1 k₀); let r := s + k₀; have hp := Real.two_pi_pos
  let q : C(I, S1) := ⟨fun t => s1Of (2 * pi * t.1),
    (continuous_eCircle.comp (by fun_prop)).subtype_mk _⟩
  let sc (z : S1) : I :=
    have := Complex.neg_pi_lt_arg z.1; have := Complex.arg_le_pi z.1
    ⟨(if 0 ≤ z.1.arg then z.1.arg else z.1.arg + 2 * pi) / (2 * pi),
      div_nonneg (by split_ifs <;> linarith) hp.le, (div_le_one hp).mpr (by split_ifs <;> linarith)⟩
  have hsc (z : S1) : q (sc z) = z := Subtype.ext <| by
    have hex : Complex.exp (z.1.arg * .I) = z.1 := by
      simpa [mem_sphere_zero_iff_norm.mp z.2] using Complex.norm_mul_exp_arg_mul_I z.1
    change eCircle (2 * pi * (sc z).1) = z.1
    simp only [sc, mul_div_cancel₀ _ hp.ne', eCircle, mul_comm Complex.I]; split_ifs
    exacts [hex, by rw [Complex.ofReal_add, add_mul, Complex.exp_add, hex,
      show ((2 * pi : ℝ) : ℂ) * .I = 2 * Real.pi * Complex.I by push_cast; rfl,
      Complex.exp_two_pi_mul_I, mul_one]]
  have hqs : Function.Surjective q := fun z => ⟨sc z, hsc z⟩
  have hq0 : q 0 = s1Of 0 := Subtype.ext (by simp [q, s1Of])
  have hq01 : q 0 = q 1 := Subtype.ext <| by
    change eCircle _ = eCircle _; simp [eCircle, mul_comm Complex.I, Complex.exp_two_pi_mul_I]
  have hqe {t₁ t₂ : I} (he : q t₁ = q t₂) : t₁ = t₂ ∨ t₁ = 0 ∧ t₂ = 1 ∨ t₁ = 1 ∧ t₂ = 0 := by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congr_arg Subtype.val he)
    have hi := congr_arg Complex.im hk; simp at hi
    have hr : (t₁.1 : ℝ) - t₂.1 = k := mul_left_cancel₀ hp.ne' (by linarith)
    have : (-1 : ℤ) ≤ k ∧ k ≤ 1 := ⟨by exact_mod_cast (by linarith [t₁.2.1, t₂.2.2] : (-1 : ℝ) ≤ k),
      by exact_mod_cast (by linarith [t₁.2.2, t₂.2.1] : (k : ℝ) ≤ 1)⟩
    rcases (by omega : k = 0 ∨ k = -1 ∨ k = 1) with rfl | rfl | rfl <;> push_cast at hr
    exacts [.inl (Subtype.ext (by linarith)),
      .inr (.inl ⟨Subtype.ext (show (t₁ : ℝ) = 0 by linarith [t₁.2.1, t₂.2.2]),
        Subtype.ext (show (t₂ : ℝ) = 1 by linarith [t₁.2.1, t₂.2.2])⟩),
      .inr (.inr ⟨Subtype.ext (show (t₁ : ℝ) = 1 by linarith [t₁.2.2, t₂.2.1]),
        Subtype.ext (show (t₂ : ℝ) = 0 by linarith [t₁.2.2, t₂.2.1])⟩)]
  obtain ⟨a, b, ha, hb, haE, hEb, hba, hab⟩ : ∃ (a : I → CMat r E.n) (b : I → CMat E.n r),
      Continuous a ∧ Continuous b ∧ (∀ t, a t * E.P (q t) = a t) ∧
        (∀ t, E.P (q t) * b t = b t) ∧ (∀ t, b t * a t = E.P (q t)) ∧ ∀ t, a t * b t = 1 := by
    obtain ⟨a, b, ha, hb, pa, pb, hba, hab⟩ : KIso (E.pullback q) (.triv I r) :=
      (idemIso_pullback_of_homotopic (f := .id I) (g := .const I 0) ⟨⟨fun p : I × I =>
        ⟨(1 - p.2.1) * p.1.1, mul_nonneg (sub_nonneg.mpr p.2.2.2) p.1.2.1,
          mul_le_one₀ (by linarith [p.2.2.1]) p.1.2.1 p.1.2.2⟩, by fun_prop⟩,
        fun _ => Subtype.ext (by simp), fun _ => Subtype.ext (by simp)⟩ (E.pullback q)).trans
        ((KIso.of_perm (E := (E.pullback q).pullback (.const I 0)) (F := (E.pullback (ptMap (s1Of
          0))).pullback (.const I ())) (.refl _) fun _ i j => congr_fun (congr_fun (congr_arg E.P
          hq0.symm) i) j).trans
          ((hk0.trans (idemIso_triv_add Unit s k₀)).pullback (.const I ())))
    exact ⟨a, b, ha, hb, fun t => idem_right_absorb (E.idem _) (pa t), fun t => idem_left_absorb
      (E.idem _) (pb t), hba, hab⟩
  have hE01 : E.P (q 1) = E.P (q 0) := congr_arg E.P hq01.symm
  have hg1 : (a 0 * b 1) * (a 1 * b 0) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (b 1), hba 1, hE01, hEb 0, hab 0]
  obtain ⟨γ, hγ0, hγ1, hγu⟩ := gl_path_to_one (isUnit_of_mul1 hg1)
  obtain ⟨γi, hγic, hγL, hγR⟩ : ∃ g : I → SqMat r, Continuous g ∧ (∀ t, g t * γ t = 1) ∧ ∀ t, γ t *
    g t = 1 := ⟨(γ ·)⁻¹, cMatInv γ.2 hγu, fun t => inv_mul_unit (hγu t), fun t
    => mul_inv_unit (hγu t)⟩
  have hdesc {W : Type} [TopologicalSpace W] (g : I → W) (hg : Continuous g) (h01 : g 0 = g 1) :
      ∃ G : C(S1, W), ∀ t, G (q t) = g t := by
    have hq (t) : g (sc (q t)) = g t := by
      rcases hqe (hsc (q t)) with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
      exacts [congr_arg g e, by rw [e1, e2, h01], by rw [e1, e2, h01.symm]]
    exact ⟨⟨g ∘ sc, (q.2.isClosedMap.isQuotientMap q.2 fun z => ⟨sc z, hsc z⟩).continuous_iff.mpr
      (hg.congr fun t => (hq t).symm)⟩, hq⟩
  obtain ⟨A, hA⟩ := hdesc (fun t => γ t * a t) (cMatMul γ.2 ha)
    (by rw [hγ0, hγ1, Matrix.one_mul, Matrix.mul_assoc, hba 1, hE01, haE 0])
  obtain ⟨B, hB⟩ := hdesc (fun t => b t * γi t) (cMatMul hb hγic) <| by
    have hi1 : a 1 * b 0 = γi 1 := by
      simpa [← hγ1, ← Matrix.mul_assoc, hγL 1] using congr_arg (γi 1 * ·) hg1
    change b 0 * γi 0 = b 1 * γi 1
    rw [show γi 0 = 1 by simpa [hγ0] using hγR 0, ← hi1, Matrix.mul_one, ← Matrix.mul_assoc, hba 1,
      hE01, hEb 0]
  have hE : kOf E = kOf (.triv S1 r) := kOf_iso <| .of_raw A B A.2 B.2
    (fun _ => Matrix.one_mul _)
    (hqs.forall.mpr fun t => by change A (q t) * _ = _; rw [hA, Matrix.mul_assoc, haE])
    (hqs.forall.mpr fun t => by change _ * B (q t) = _; rw [hB, ← Matrix.mul_assoc, hEb])
    (fun _ => Matrix.mul_one _)
    (hqs.forall.mpr fun t => by
      change B (q t) * A (q t) = _
      rw [hA, hB, Matrix.mul_assoc, ← Matrix.mul_assoc (γi t), hγL t, Matrix.one_mul, hba])
    (hqs.forall.mpr fun t => by
      change A (q t) * B (q t) = 1
      rw [hA, hB, Matrix.mul_assoc, ← Matrix.mul_assoc (a t), hab, Matrix.one_mul, hγR t])
  rw [kOf_dsum, ← kOf_triv_add] at hE; exact sub_eq_zero.mpr (add_right_cancel hE)

end

private abbrev Sph (k : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1
private instance (k : ℕ) : CompactSpace (Sph k) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
private abbrev eMk {n : ℕ} (f : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 f
private lemma cEucMk {n : ℕ} {f : Z → Fin n → ℝ} (hf : ∀ i, Continuous (f · i)) :
    Continuous fun z => eMk (f z) := (PiLp.continuous_toLp 2 _).comp (continuous_pi hf)
private lemma euc_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : ‖v‖ ^ 2 = ∑ i, v i ^ 2 := by
  rw [EuclideanSpace.norm_eq, sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  exact sum_congr rfl fun _ _ => norm_eq_abs _ ▸ sq_abs _
private lemma sph_sq {k : ℕ} (x : Sph k) : ∑ i : Fin (k + 1), x.1 i ^ 2 = 1 := by
  rw [← euc_sq, mem_sphere_zero_iff_norm.mp x.2, one_pow]
private lemma sph_le1 {k : ℕ} (x : Sph k) (i : Fin (k + 1)) : x.1 i ^ 2 ≤ 1 :=
  (single_le_sum (f := (x.1 · ^ 2)) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans (sph_sq x).le
private lemma sph_tail_sq {k : ℕ} (x : Sph k) : ∑ i : Fin k, x.1 i.succ ^ 2 = 1 - x.1 0 ^ 2 := by
  have := sph_sq x; rw [Fin.sum_univ_succ] at this; linarith
private abbrev sMk {k : ℕ} (f : Fin (k + 1) → ℝ) (hf : ∑ i, f i ^ 2 = 1) : Sph k :=
  ⟨eMk f, mem_sphere_zero_iff_norm.mpr <| (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ((euc_sq
    _).trans (hf.trans (one_pow 2).symm))⟩
private lemma sphMk_apply {k : ℕ} (f : Fin (k + 1) → ℝ) (hf : ∑ i, f i ^ 2 = 1) (i : Fin (k + 1)) :
    (sMk f hf).1 i = f i := rfl
private lemma sExt {k : ℕ} {x y : Sph k} (h : ∀ i, x.1 i = y.1 i) : x = y :=
  Subtype.ext (PiLp.ext h)
private def sBase (k : ℕ) : Sph k := sMk (fun i => if i = 0 then -1 else 0) (by simp)
private def sphNorth (k : ℕ) : Sph k := sMk (fun i => if i = 0 then 1 else 0) (by simp)
private lemma sph_eq_base_iff {k : ℕ} (x : Sph k) : x = sBase k ↔ x.1 0 = -1 :=
  ⟨(· ▸ rfl), fun h0 => sExt <| Fin.cases (by simpa [sBase] using h0) fun j => by
    have ht := h0 ▸ sph_tail_sq x
    have hle := (single_le_sum (f := fun l : Fin k => x.1 l.succ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans (by linarith : _ ≤ (0 : ℝ))
    simp [sBase, Fin.succ_ne_zero, sq_eq_zero_iff.mp (hle.antisymm (sq_nonneg _))]⟩
private def sGeo (k : ℕ) (x y : Sph k) (t : ℝ) : Sph k :=
  let v := (1 - t) • x.1 + t • y.1
  if hv : v = 0 then x
  else ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
private lemma sGeo_ends (k : ℕ) (x y : Sph k) : sGeo k x y 0 = x ∧ sGeo k x y 1 = y := by
  have hne (z : Sph k) : z.1 ≠ 0 := fun h => by simpa [h] using norm_eq_of_mem_sphere z
  simp [sGeo, dif_neg (hne x), dif_neg (hne y)]
private lemma cSphGeo {k : ℕ} {A : Type} [TopologicalSpace A] {fx fy : A → Sph k} {ft : A → ℝ}
    (hx : Continuous fx) (hy : Continuous fy) (ht : Continuous ft) (h0 : ∀ a, 0 ≤ ft a) (h1 : ∀ a,
    ft a ≤ 1) (hne : ∀ a, (fx a).1 + (fy a).1 ≠ 0) : Continuous fun a => sGeo k (fx a) (fy a) (ft
    a) := by
  let v (a) := (1 - ft a) • (fx a).1 + ft a • (fy a).1; have hv : Continuous v := by fun_prop
  have hvn (a) : v a ≠ 0 := fun he => hne a <| by
    have hn := congr_arg norm ((eq_neg_of_add_eq_zero_left he).trans (neg_smul ..).symm)
    simp only [norm_smul, norm_eq_abs, abs_neg, abs_of_nonneg (h0 a), abs_of_nonneg (sub_nonneg.mpr
      (h1 a)), norm_eq_of_mem_sphere, mul_one] at hn
    have h2 : (2 : ℝ) • v a = 0 := by simp [he]
    dsimp [v] at h2; rw [show ft a = 1 / 2 by linarith, smul_add, smul_smul, smul_smul] at h2
    norm_num at h2; simpa using h2
  exact (Continuous.subtype_mk ((hv.norm.inv₀ fun a => norm_ne_zero_iff.mpr (hvn a)).smul hv)
    fun a => by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hvn a))]).congr
    fun a => Subtype.ext (by dsimp only [sGeo]; rw [dif_neg (hvn a)]; rfl)
private lemma sph_geo_hom {k : ℕ} {f g : C(Z, Sph k)} (hna : ∀ z, (f z).1 + (g z).1 ≠ 0)
    : ∃ H : C(Z × I, Sph k), (∀ z, H (z, 0) = f z) ∧ ∀ z, H (z, 1) = g z :=
  ⟨⟨fun p => sGeo k (f p.1) (g p.1) p.2.1,
    cSphGeo (by fun_prop) (by fun_prop) (by fun_prop) (·.2.2.1) (·.2.2.2) (hna ·.1)⟩,
    fun _ => (sGeo_ends k ..).1, fun _ => (sGeo_ends k ..).2⟩
private def negSph (k : ℕ) : C(Sph k, Sph k) :=
  ⟨fun x => ⟨-x.1, by simp [norm_eq_of_mem_sphere]⟩, continuous_subtype_val.neg.subtype_mk _⟩
private lemma sph_rot {k : ℕ} (hk : 1 ≤ k) (p : Sph k) : ∃ R : C(Sph k, Sph k), R p =
    sBase k ∧
      ∃ H : C(Sph k × I, Sph k), (∀ x, H (x, 0) = R x) ∧ ∀ x, H (x, 1) = x := by
  have hc2 := sph_le1 p 0; let s := sqrt (1 - p.1 0 ^ 2)
  let u (i : Fin k) : ℝ := if s = 0 then if i.1 = 0 then 1 else 0 else s⁻¹ * p.1 i.succ
  have hu2 : ∑ i, u i ^ 2 = 1 := by
    by_cases hs : s = 0
    · simp only [u, if_pos hs]
      rw [Finset.sum_eq_single ⟨0, hk⟩ (fun _ _ h => by simp [Fin.ext_iff.not.mp h]) (by simp)]
      simp
    · simp only [u, if_neg hs, mul_pow, inv_pow, ← mul_sum, sph_tail_sq p]
      rw [← sq_sqrt (sub_nonneg.mpr hc2)]; exact inv_mul_cancel₀ (pow_ne_zero 2 hs)
  have hpu (i : Fin k) : s * u i = p.1 i.succ := by
    by_cases hs : s = 0
    · have ht : ∑ j : Fin k, p.1 j.succ ^ 2 = 0 := by
        rw [sph_tail_sq]; linarith [(Real.sqrt_eq_zero (by linarith)).mp hs]
      rw [hs, zero_mul]
      exact (sq_eq_zero_iff.mp <| ((single_le_sum (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)).trans ht.le).antisymm (sq_nonneg _)).symm
    · simp only [u, if_neg hs, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  let dp (x : Sph k) := ∑ j : Fin k, u j * x.1 j.succ
  let rf (θ : ℝ) (x : Sph k) : Fin (k + 1) → ℝ := Fin.cases
    (cos θ * x.1 0 - sin θ * dp x)
    fun i => x.1 i.succ + (sin θ * x.1 0 + (cos θ - 1) * dp x) * u i
  have hr2 (θ : ℝ) (x : Sph k) : ∑ j, rf θ x j ^ 2 = 1 := by
    rw [Fin.sum_univ_succ]; simp only [rf, Fin.cases_zero, Fin.cases_succ]
    set a := sin θ * x.1 0 + (cos θ - 1) * dp x
    have : ∑ i : Fin k, (x.1 i.succ + a * u i) ^ 2 =
        (∑ i : Fin k, x.1 i.succ ^ 2) + 2 * a * dp x + a ^ 2 * ∑ i, u i ^ 2 := by
      simp_rw [show ∀ i : Fin k, (x.1 i.succ + a * u i) ^ 2 =
        x.1 i.succ ^ 2 + 2 * a * (u i * x.1 i.succ) + a ^ 2 * u i ^ 2 from fun _ => by ring]
      simp [sum_add_distrib, ← mul_sum, dp]
    rw [this, sph_tail_sq, hu2]
    linear_combination (x.1 0 ^ 2 + dp x ^ 2) * Real.sin_sq_add_cos_sq θ
  let θ₀ := Real.arccos (-p.1 0)
  let H : C(Sph k × I, Sph k) := ⟨fun q => sMk (rf ((1 - q.2.1) * θ₀) q.1) (hr2 _ _),
    (cEucMk <| Fin.cases (by dsimp [rf, dp]; fun_prop)
      fun _ => by dsimp [rf, dp]; fun_prop).subtype_mk _⟩
  have hcos : cos θ₀ = -p.1 0 := Real.cos_arccos
    (by linarith [show 0 ≤ p.1 0 ^ 2 - 2 * p.1 0 + 1 by linear_combination sq_nonneg (p.1 0 - 1)])
    (by linarith [show 0 ≤ p.1 0 ^ 2 + 2 * p.1 0 + 1 by linear_combination sq_nonneg (p.1 0 + 1)])
  have hsin : sin θ₀ = s := by dsimp [θ₀, s]; rw [Real.sin_arccos, neg_sq]
  have hdp : dp p = s := by
    simp_rw [dp, ← hpu, ← mul_left_comm s, ← sq, ← mul_sum, hu2, mul_one]
  have h0 : H (p, 0) = sBase k := sExt <| Fin.cases
    (by
      change rf ((1 - 0) * θ₀) p 0 = -1
      simp only [sub_zero, one_mul, rf, Fin.cases_zero, hcos, hsin, hdp, s, ← sq,
        sq_sqrt (sub_nonneg.mpr hc2)]; ring)
    fun i => by
      change rf ((1 - 0) * θ₀) p i.succ = 0
      simp only [sub_zero, one_mul, rf, Fin.cases_succ, hcos, hsin, hdp]; linear_combination -hpu i
  exact ⟨H.comp ⟨(·, 0), continuous_id.prodMk continuous_const⟩, h0, H, fun _ => rfl,
    fun _ => sExt <| Fin.cases (by simp [H, rf]) fun _ => by simp [H, rf]⟩
private lemma kMap_eq_zero_of_avoid {k : ℕ} (hk : 1 ≤ k) [CompactSpace Z] (f : C(Z, Sph k)) (p : Sph
    k) (hfp : ∀ z, f z ≠ p) {u : KGrp (Sph k)} (hu : u ∈ KRed (Sph k) (sBase k)) : kMap f u = 0
    := by
  obtain ⟨H₁, h10, h11⟩ := sph_geo_hom (f := f) (g := .const Z (negSph k p))
    fun z h => hfp z (Subtype.ext (by simpa [negSph, add_neg_eq_zero] using h))
  obtain ⟨R, hR, H₂, h20, h21⟩ := sph_rot hk (negSph k p)
  rw [kMap_hom H₁ h10 h11, ← (kMap_hom H₂ h20 h21 u).trans (kMap_id _ u), kMap_comp]
  exact kMap_const0 _ (fun _ => hR) hu
private def rfCoord (k : ℕ) (j : Fin (k + 1)) : C(Sph k, Sph k) :=
  ⟨fun x => sMk (fun i => if i = j then -x.1 i else x.1 i)
      ((sum_congr rfl fun _ _ => by split_ifs <;> simp).trans (sph_sq x)),
    (cEucMk fun _ => by split_ifs <;> fun_prop).subtype_mk _⟩
private def swCoord (k : ℕ) (i j : Fin (k + 1)) : C(Sph k, Sph k) :=
  ⟨fun x => sMk (fun l => x.1 (Equiv.swap i j l))
      ((Equiv.sum_comp (Equiv.swap i j) (x.1 · ^ 2)).trans (sph_sq x)),
    (cEucMk fun _ => by fun_prop).subtype_mk _⟩
private lemma swapCoord_hom_refl (k : ℕ) {i j : Fin (k + 1)} (hij : i ≠ j) : ∃ H : C(Sph k ×
    I, Sph k), (∀ x, H (x, 0) = rfCoord k j x) ∧
      ∀ x, H (x, 1) = swCoord k i j x := by
  let g (p : Sph k × I) (l : Fin (k + 1)) : ℝ :=
    let c := cos (pi / 2 * p.2.1); let s := sin (pi / 2 * p.2.1)
    if l = i then c * p.1.1 i + s * p.1.1 j
    else if l = j then s * p.1.1 i - c * p.1.1 j else p.1.1 l
  refine ⟨⟨fun p => sMk (g p) <| by
      rw [← Finset.sum_sdiff (Finset.subset_univ {i, j}), Finset.sum_pair hij,
        show g p i ^ 2 + g p j ^ 2 = p.1.1 i ^ 2 + p.1.1 j ^ 2 by
          dsimp [g]; rw [if_pos rfl, if_neg hij.symm, if_pos rfl]
          linear_combination (p.1.1 i ^ 2 + p.1.1 j ^ 2) * Real.sin_sq_add_cos_sq (pi / 2 *
            p.2.1),
        sum_congr (g := (p.1.1 · ^ 2)) rfl fun l hl => by simp_all [g],
        ← Finset.sum_pair (f := (p.1.1 · ^ 2)) hij,
        Finset.sum_sdiff (Finset.subset_univ _), sph_sq],
    (cEucMk fun _ => by dsimp [g]; split_ifs <;> fun_prop).subtype_mk _⟩,
    fun _ => sExt fun _ => by dsimp [g, rfCoord]; split_ifs <;> simp_all,
    fun _ => sExt fun _ => by
      dsimp [g, swCoord]; rw [Equiv.swap_apply_def]; split_ifs <;> simp_all⟩
private def sph1HomeoS1 : Sph 1 ≃ₜ S1 where
  toFun x := ⟨(-x.1 0 : ℝ) + x.1 1 * .I, mem_sphere_zero_iff_norm.mpr <|
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      have := sph_sq x
      simp [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply] at *; linarith⟩
  invFun z := sMk ![-z.1.re, z.1.im] (by
    have h := mem_sphere_zero_iff_norm.mp z.2; have : ‖z.1‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    simp [Fin.sum_univ_two]; linarith)
  left_inv _ := sExt fun i => by fin_cases i <;> simp
  right_inv _ := Subtype.ext (Complex.ext (by simp) (by simp))
  continuous_toFun := (by fun_prop : Continuous _).subtype_mk _
  continuous_invFun :=
    (cEucMk fun i => by fin_cases i <;> dsimp <;> fun_prop).subtype_mk _
private def sph2ToS2 : Sph 2 ≃ₜ S2 where
  toFun x := ⟨((x.1 1 : ℝ) + x.1 2 * .I, x.1 0), by
    have := sph_sq x
    simp [Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply] at *; linarith⟩
  invFun p := sMk ![p.1.2, p.1.1.re, p.1.1.im] (by
    have := p.2; simp [Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply] at *; linarith)
  left_inv _ := sExt fun i => by fin_cases i <;> simp
  right_inv _ := Subtype.ext (Prod.ext (Complex.ext (by simp) (by simp)) (by simp))
  continuous_toFun := Continuous.subtype_mk (by fun_prop) fun x => by
    have := sph_sq x
    simp [Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply] at *; linarith
  continuous_invFun :=
    (cEucMk fun i => by fin_cases i <;> dsimp <;> fun_prop).subtype_mk _
private lemma sph2HomeoS2_base : sph2ToS2 (sBase 2) = s2Pt :=
  Subtype.ext (Prod.ext (by simp [sph2ToS2, sBase, s2Pt]) rfl)
private def stereo {k : ℕ} (v : Fin k → ℝ) : Sph k :=
  let s := ∑ i, v i ^ 2
  sMk (fun j => if hj : j.1 = 0 then (1 - s) / (1 + s)
    else 2 * v ⟨j.1 - 1, by omega⟩ / (1 + s)) (by
    have hs : 0 < 1 + s := by
      linarith [sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (v i)]
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero,
      Nat.add_sub_cancel, Fin.eta, div_pow, mul_pow, ← sum_div, ← mul_sum]
    change _ = (1 : ℝ); field_simp [hs.ne']; dsimp [s]; ring)
private def sterInv {k : ℕ} (x : Sph k) (i : Fin k) : ℝ := x.1 i.succ / (1 + x.1 0)
private lemma add1_pos_ne {k : ℕ} {x : Sph k} (hx : x ≠ sBase k) : 0 < 1 + x.1 0 :=
  (by nlinarith [sph_le1 x 0] : (0 : ℝ) ≤ _).lt_of_ne
    fun h => hx ((sph_eq_base_iff x).mpr (by linarith))
private lemma stereoInv_sum_sq {k : ℕ} {x : Sph k} (hx : x ≠ sBase k) : 1 + ∑ i, sterInv x i ^ 2
    = 2 / (1 + x.1 0) := by
  have hα := add1_pos_ne hx
  simp only [sterInv, div_pow, ← sum_div, sph_tail_sq x]; field_simp [hα.ne']; ring
private lemma stereo_ne_base {k : ℕ} (v : Fin k → ℝ) : stereo v ≠ sBase k := fun h => by
  have hs : 0 ≤ ∑ i, v i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith [(div_eq_iff (by linarith : 1 + ∑ i, v i ^ 2 ≠ 0)).mp ((sph_eq_base_iff _).mp h)]
private lemma stereo_stereoInv {k : ℕ} {x : Sph k} (hx : x ≠ sBase k) : stereo (sterInv x) = x
    := sExt fun j => by
  have hα := add1_pos_ne hx; have hs := stereoInv_sum_sq hx
  dsimp only [stereo, sphMk_apply]; split_ifs with hj
  · rw [show j = 0 from Fin.ext hj, show 1 - ∑ i, sterInv x i ^ 2 =
      2 - (1 + ∑ i, sterInv x i ^ 2) by ring, hs]; field_simp [hα.ne']; ring
  · rw [hs]; dsimp [sterInv]; field_simp [hα.ne']; exact congr_arg x.1 (Fin.ext (by dsimp; omega))
private lemma stereoInv_stereo {k : ℕ} (v : Fin k → ℝ) : sterInv (stereo v) = v :=
  funext fun _ => by
    have hs : 0 < 1 + ∑ j, v j ^ 2 := by
      linarith [sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (v j)]
    simp only [sterInv, stereo, Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero,
      Nat.add_sub_cancel, Fin.eta]; field_simp [hs.ne']; ring
private def finCat {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ) (i : Fin (a + b)) : ℝ :=
  if h : i.1 < a then u ⟨i.1, h⟩ else v ⟨i.1 - a, by omega⟩
private lemma finCat_sum_sq {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ) : ∑ i, finCat u v i ^ 2 = (∑
    i, u i ^ 2) + ∑ j, v j ^ 2 := by
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  exact congr_arg₂ _ (sum_congr rfl fun i _ => by simp [finCat, i.2])
    (sum_congr rfl fun _ _ => by simp [finCat])
private def sphSmashCoord {a b : ℕ} (x : Sph a) (y : Sph b) (k : Fin (a + b + 1)) : ℝ :=
  let α := 1 + x.1 0; let β := 1 + y.1 0; let D := 2 * α + 2 * β - α * β
  if k.1 = 0 then if D = 0 then -1 else 2 * α * β / D - 1
  else if h : k.1 ≤ a then 2 * β * x.1 ⟨k.1, by omega⟩ / D
  else 2 * α * y.1 ⟨k.1 - a, by omega⟩ / D
private lemma sphSmashCoord_eq_stereo {a b : ℕ} {x : Sph a} {y : Sph b} (hx : x ≠ sBase a) (hy : y
    ≠ sBase b) (k : Fin (a + b + 1)) : sphSmashCoord x y k = (stereo (finCat (sterInv x)
    (sterInv y))).1 k := by
  have hα := add1_pos_ne hx; have hβ := add1_pos_ne hy
  set α := 1 + x.1 0; set β := 1 + y.1 0; set D := 2 * α + 2 * β - α * β
  have hD : 0 < D := by nlinarith [sph_le1 x 0, sph_le1 y 0]
  have hs : 1 + ∑ i, finCat (sterInv x) (sterInv y) i ^ 2 = D / (α * β) := by
    rw [finCat_sum_sq, show ∑ i, sterInv x i ^ 2 = 2 / α - 1 by linarith [stereoInv_sum_sq hx],
      show ∑ j, sterInv y j ^ 2 = 2 / β - 1 by linarith [stereoInv_sum_sq hy]]
    dsimp [D]; field_simp [hα.ne', hβ.ne']; ring
  dsimp only [sphSmashCoord, stereo, sphMk_apply]; by_cases hk0 : k.1 = 0
  · rw [if_pos hk0, if_neg hD.ne', dif_pos hk0,
      show 1 - ∑ i, finCat _ _ i ^ 2 = 2 - (1 + ∑ i, finCat _ _ i ^ 2) by ring, hs]
    change 2 * α * β / D - 1 = _; field_simp [hα.ne', hβ.ne', hD.ne']
  · rw [if_neg hk0, dif_neg hk0, hs]; dsimp only [finCat, sterInv]
    by_cases hka : k.1 ≤ a
    · rw [dif_pos hka, dif_pos (by omega : k.1 - 1 < a),
        show (⟨k.1 - 1, by omega⟩ : Fin a).succ = ⟨k.1, by omega⟩ from Fin.ext (by dsimp; omega)]
      change 2 * β * _ / D = 2 * (_ / α) / (D / (α * β)); field_simp [hα.ne', hβ.ne', hD.ne']
    · rw [dif_neg hka, dif_neg (by omega : ¬k.1 - 1 < a),
        show (⟨k.1 - 1 - a, by omega⟩ : Fin b).succ = ⟨k.1 - a, by omega⟩ from
          Fin.ext (by dsimp; omega)]
      change 2 * α * _ / D = 2 * (_ / β) / (D / (α * β)); field_simp [hα.ne', hβ.ne', hD.ne']
private lemma sphSmashCoord_base {a b : ℕ} {x : Sph a} {y : Sph b} (h : x = sBase a ∨ y = sBase
    b) (k : Fin (a + b + 1)) : sphSmashCoord x y k = (sBase (a + b)).1 k := by
  dsimp only [sphSmashCoord, sBase, sphMk_apply]; by_cases hk0 : k.1 = 0
  · rw [if_pos hk0, if_pos (Fin.ext hk0)]
    rcases h.imp (sph_eq_base_iff x).mp (sph_eq_base_iff y).mp with h0 | h0 <;> simp only [h0] <;>
      split_ifs <;> ring
  · rw [if_neg hk0, if_neg (Fin.ne_of_val_ne hk0)]
    have hb0 {m} (j : Fin (m + 1)) (hj : j.1 ≠ 0) : (sBase m).1 j = 0 :=
      if_neg (Fin.ne_of_val_ne hj)
    by_cases hka : k.1 ≤ a <;> rcases h with rfl | rfl
    · rw [dif_pos hka, hb0 (m := a) ⟨k.1, _⟩ hk0]; simp
    · rw [dif_pos hka]; simp [show (sBase b).1 0 = -1 from rfl]
    · rw [dif_neg hka]; simp [show (sBase a).1 0 = -1 from rfl]
    · rw [dif_neg hka, hb0 ⟨k.1 - a, _⟩ (by dsimp; omega)]; simp
private def sphSmRaw (a b : ℕ) : C(Sph a × Sph b, Sph (a + b)) :=
  ⟨fun p => sMk (sphSmashCoord p.1 p.2) <| by
      by_cases h : p.1 = sBase a ∨ p.2 = sBase b
      · simp_rw [sphSmashCoord_base h]; exact sph_sq _
      · simp_rw [sphSmashCoord_eq_stereo (not_or.mp h).1 (not_or.mp h).2]; exact sph_sq _,
   continuous_iff_continuousAt.mpr fun ⟨x, y⟩ => by
     by_cases h : x = sBase a ∨ y = sBase b
     · refine Metric.continuousAt_iff.mpr fun ε hε => ?_
       have hc0 : Continuous fun p : Sph a × Sph b =>
           if x = sBase a then 1 + p.1.1 0 else 1 + p.2.1 0 := by split_ifs <;> fun_prop
       obtain ⟨r, hr, hrb⟩ :=
         Metric.continuousAt_iff.mp hc0.continuousAt (ε ^ 2 / 2) (by positivity)
       refine ⟨r, hr, fun ⟨u, v⟩ huv => ?_⟩
       have hxy0 : (if x = sBase a then 1 + x.1 0 else 1 + y.1 0) = 0 := by
         split_ifs with hx
         · simp [hx, sBase]
         · simp [h.resolve_left hx, sBase]
       have hval : (if x = sBase a then 1 + u.1 0 else 1 + v.1 0) < ε ^ 2 / 2 :=
         (le_abs_self _).trans_lt (by simpa [hxy0] using hrb huv)
       change dist (sMk _ _) (sMk _ _) < ε
       rw [show sMk (sphSmashCoord x y) _ = sBase _ from sExt (sphSmashCoord_base h)]
       by_cases h0 : u = sBase a ∨ v = sBase b
       · rwa [show sMk (sphSmashCoord u v) _ = sBase _ from sExt (sphSmashCoord_base h0),
           dist_self]
       rcases not_or.mp h0 with ⟨hu, hv⟩; set w := finCat (sterInv u) (sterInv v)
       have hws : 0 < 1 + ∑ i, w i ^ 2 := by
         linarith [sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (w i)]
       rw [show sMk (sphSmashCoord u v) _ = stereo w from sExt (sphSmashCoord_eq_stereo hu hv),
         Subtype.dist_eq, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le,
         show ‖(stereo w).1 - (sBase (a + b)).1‖ ^ 2 = 4 / (1 + ∑ i, w i ^ 2) by
           rw [euc_sq, Fin.sum_univ_succ]; simp only [PiLp.sub_apply, stereo, sBase,
             Fin.val_zero, ↓reduceDIte, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
             Fin.succ_ne_zero, sub_zero, Nat.add_sub_cancel, Fin.eta, div_pow, mul_pow,
             ← sum_div, ← mul_sum]; field_simp [hws.ne']; ring]
       have h4 : 4 / (4 / ε ^ 2) = ε ^ 2 := by field_simp [hε.ne']
       refine (div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 4) (by positivity) ?_).trans_eq h4
       rw [finCat_sum_sq, show (4 : ℝ) / ε ^ 2 = 2 / (ε ^ 2 / 2) by ring]
       have : 0 ≤ ∑ i, sterInv u i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
       have : 0 ≤ ∑ j, sterInv v j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
       split_ifs at hval
       · linarith [stereoInv_sum_sq hu, div_lt_div_of_pos_left two_pos (add1_pos_ne hu)
           hval]
       · linarith [stereoInv_sum_sq hv, div_lt_div_of_pos_left two_pos (add1_pos_ne hv)
           hval]
     · rcases not_or.mp h with ⟨hx, hy⟩
       refine Topology.IsInducing.subtypeVal.continuousAt_iff.mpr <| piLp_continuousAt_iff.mpr fun k
         => ?_
       have hDc : ContinuousAt (fun p : Sph a × Sph b =>
         2 * (1 + p.1.1 0) + 2 * (1 + p.2.1 0) - (1 + p.1.1 0) * (1 + p.2.1 0)) (x, y) :=
         (by fun_prop : Continuous _).continuousAt
       have hD0 : 2 * (1 + x.1 0) + 2 * (1 + y.1 0) - (1 + x.1 0) * (1 + y.1 0) ≠ 0 :=
         (by nlinarith [add1_pos_ne hx, add1_pos_ne hy, sph_le1 x 0,
           sph_le1 y 0] : (0 : ℝ) < _).ne'
       change ContinuousAt (fun p : Sph a × Sph b => sphSmashCoord p.1 p.2 k) (x, y)
       dsimp only [sphSmashCoord]; by_cases hk0 : k.1 = 0
       · simp only [if_pos hk0]
         exact ((((by fun_prop : Continuous fun p : Sph a × Sph b =>
             2 * (1 + p.1.1 0) * (1 + p.2.1 0)).continuousAt).div hDc hD0).sub
           continuousAt_const).congr ((hDc.eventually_ne hD0).mono fun _ h => (if_neg h).symm)
       · simp only [if_neg hk0]; split_ifs <;>
           exact ((by fun_prop : Continuous _).continuousAt).div hDc hD0⟩
private lemma sphSmRaw_stereo {a b : ℕ} {x : Sph a} {y : Sph b} (hx : x ≠ sBase a) (hy : y ≠
    sBase b) : sphSmRaw a b (x, y) = stereo (finCat (sterInv x) (sterInv y)) :=
  sExt (sphSmashCoord_eq_stereo hx hy)
private lemma sphSmRaw_base {a b : ℕ} (x : Sph a) (y : Sph b) : sphSmRaw a b (x, y) =
    sBase (a + b) ↔ x = sBase a ∨ y = sBase b := ⟨fun h => Classical.byContradiction fun hc =>
    stereo_ne_base _ ((sphSmRaw_stereo (not_or.mp hc).1 (not_or.mp hc).2).symm.trans h),
   fun h => sExt (sphSmashCoord_base h)⟩
private def sphSm (a b : ℕ) : Smash (Sph a) (Sph b) (sBase a) (sBase b) ≃ₜ Sph (a + b)
    := collapseHomeo (isClosed_wedge _ _) (sphSmRaw a b) (sBase _) (fun p =>
    (sphSmRaw_base p.1 p.2).trans mem_wedge_iff.symm)
    (fun z hz => ⟨(stereo fun i => sterInv z (Fin.castAdd b i),
        stereo fun j => sterInv z (Fin.natAdd a j)), by
      rw [sphSmRaw_stereo (stereo_ne_base _) (stereo_ne_base _), stereoInv_stereo,
        stereoInv_stereo, show finCat _ _ = sterInv z from funext fun _ => by
          dsimp [finCat]; split_ifs <;> [rfl; exact congr_arg _ (Fin.ext (by dsimp; omega))],
        stereo_stereoInv hz]⟩)
    fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h1 he => by
      rcases not_or.mp (mt mem_wedge_iff.mpr h1) with ⟨hx₁, hy₁⟩
      rcases not_or.mp (fun h => h1 (mem_wedge_iff.mpr ((sphSmRaw_base _ _).mp
        (he.trans ((sphSmRaw_base _ _).mpr h))))) with ⟨hx₂, hy₂⟩
      rw [sphSmRaw_stereo hx₁ hy₁, sphSmRaw_stereo hx₂ hy₂] at he
      have hc :=
        (stereoInv_stereo _).symm.trans ((congr_arg sterInv he).trans (stereoInv_stereo _))
      exact Prod.ext ((stereo_stereoInv hx₁).symm.trans <|
          (funext fun i : Fin a => by simpa [finCat, i.2] using congr_fun hc (Fin.castAdd b i)) ▸
            stereo_stereoInv hx₂)
        ((stereo_stereoInv hy₁).symm.trans <|
          (funext fun j => by simpa [finCat] using congr_fun hc (Fin.natAdd a j)) ▸ stereo_stereoInv
            hy₂)
private lemma sphSmash_map (a b : ℕ) (x : Sph a) (y : Sph b) : sphSm a b (smMap
    (sBase a) (sBase b) (x, y)) = sphSmRaw a b (x, y) := rfl
private lemma sphSmash_base (a b : ℕ) : sphSm a b (smBase (sBase a) (sBase b)) =
    sBase (a + b) := rfl
private lemma sphSmashRaw_assoc {a b c : ℕ} (x : Sph a) (y : Sph b) (z : Sph c) (k : Fin (a + b + c
    + 1)) : (sphSmRaw (a + b) c (sphSmRaw a b (x, y), z)).1 k =
      (sphSmRaw a (b + c) (x, sphSmRaw b c (y, z))).1 ⟨k.1, by omega⟩ := by
  by_cases h : x = sBase a ∨ y = sBase b ∨ z = sBase c
  · rw [(sphSmRaw_base _ _).mpr (by rw [sphSmRaw_base]; exact or_assoc.mpr h),
      (sphSmRaw_base _ _).mpr (by rw [sphSmRaw_base]; exact h)]
    dsimp [sBase]; by_cases hk : k.1 = 0 <;> simp [Fin.ext_iff, hk]
  rcases not_or.mp h with ⟨hx, h⟩; rcases not_or.mp h with ⟨hy, hz⟩
  rw [sphSmRaw_stereo (by simp [sphSmRaw_base, hx, hy]) hz, sphSmRaw_stereo hx
    hy, stereoInv_stereo, sphSmRaw_stereo hx (by simp [sphSmRaw_base, hy, hz]),
    sphSmRaw_stereo hy hz, stereoInv_stereo]
  let wL := finCat (finCat (sterInv x) (sterInv y)) (sterInv z)
  let wR := finCat (sterInv x) (finCat (sterInv y) (sterInv z))
  have hw (i : Fin (a + b + c)) : wL i = wR ⟨i.1, by omega⟩ := by
    dsimp [wL, wR, finCat]; split_ifs <;>
      first | rfl | omega | exact congr_arg _ (Fin.ext (by dsimp; omega))
  dsimp only [stereo, sphMk_apply]
  rw [(sum_congr rfl fun i _ => congr_arg (· ^ 2) (hw i)).trans
    ((finCongr (Nat.add_assoc a b c)).sum_comp (wR · ^ 2))]
  split_ifs <;> [rfl; exact congr_arg (2 * · / _) (hw _)]
private def kRedHomeo (e : X ≃ₜ Y) {x₀ : X} {y₀ : Y} (h0 : e x₀ = y₀) : KRed X x₀ ≃+ KRed Y y₀ where
  toFun u := ⟨kMap (toCM e.symm) u.1, kMap_kRed _ (e.symm_apply_eq.mpr h0.symm) u.2⟩
  invFun v := ⟨kMap (toCM e) v.1, kMap_kRed _ h0 v.2⟩
  left_inv u := Subtype.ext <| (kMap_comp ..).trans <| (congr_arg (kMap · u.1) (ext
    e.symm_apply_apply)).trans (kMap_id _ u.1)
  right_inv v := Subtype.ext <| (kMap_comp ..).trans <| (congr_arg (kMap · v.1) (ext
    e.apply_symm_apply)).trans (kMap_id _ v.1)
  map_add' _ _ := Subtype.ext (map_add ..)
private def smashHomeoCongr {X₁ X₂ Y₁ Y₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] (e₁ : X₁ ≃ₜ X₂) (e₂ : Y₁ ≃ₜ Y₂) {x₁ : X₁} {x₂ : X₂}
    {y₁ : Y₁} {y₂ : Y₂} (hx : e₁ x₁ = x₂) (hy : e₂ y₁ = y₂) : Smash X₁ Y₁ x₁ y₁ ≃ₜ Smash X₂ Y₂ x₂ y₂
    where
  toFun := smMap2 (toCM e₁) (toCM e₂) hx hy
  invFun := smMap2 (toCM e₁.symm) (toCM e₂.symm) (e₁.symm_apply_eq.mpr hx.symm)
    (e₂.symm_apply_eq.mpr hy.symm)
  left_inv := ind (Sum.rec (fun p =>
    congr_arg (smMap x₁ y₁) (Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)))
    fun _ => rfl)
  right_inv := ind (Sum.rec (fun p =>
    congr_arg (smMap x₂ y₂) (Prod.ext (e₁.apply_symm_apply p.1) (e₂.apply_symm_apply p.2)))
    fun _ => rfl)
  continuous_toFun := (smMap2 _ _ hx hy).2
  continuous_invFun := (smMap2 _ _ _ _).2
private def bottSphStep (k : ℕ) : KRed (Sph k) (sBase k) ≃+ KRed (Sph (k + 2)) (sBase (k + 2))
    := (bottSm (sBase k)).trans <| kRedHomeo ((smashHomeoCongr (.refl _) sph2ToS2.symm rfl
    (sph2ToS2.symm_apply_eq.mpr sph2HomeoS2_base.symm)).trans (sphSm k 2))
    (sphSmash_base k 2)
private lemma kRed_odd : ∀ (m : ℕ) {u : KGrp (Sph (2 * m + 1))}, u ∈ KRed (Sph (2 * m + 1))
    (sBase (2 * m + 1)) → u = 0
  | 0, _, hu => (kMap_homeo_zero sph1HomeoS1.symm).mp
      (kRed_s1_eq_zero ((kRedHomeo sph1HomeoS1 (Subtype.ext (by simp [sph1HomeoS1, sBase, s1Of,
        eCircle]))) ⟨_, hu⟩).2)
  | m + 1, _, hu =>
      let e := (bottSphStep (2 * m + 1)).symm
      congr_arg Subtype.val <| e.injective (a₂ := 0) <| Subtype.ext <| (kRed_odd m (e ⟨_,
        hu⟩).2).trans (congr_arg Subtype.val (map_zero e).symm)
private lemma sph0_cases (x : Sph 0) : x = sphNorth 0 ∨ x = sBase 0 :=
  (sq_eq_one_iff.mp (by have h := sph_sq x; rwa [Fin.sum_univ_one] at h)).imp
    (fun h => sExt fun i => by fin_cases i; exact h)
    fun h => sExt fun i => by fin_cases i; exact h
private lemma cont_sph0_ite {X α : Type} [TopologicalSpace X] [TopologicalSpace α] {f g : X → α} (hf
    : Continuous f) (hg : Continuous g) : Continuous fun p : X × Sph 0 => if 0 ≤ p.2.1 0 then g p.1
    else f p.1 :=
  continuous_iff_continuousAt.mpr fun ⟨_, s⟩ => by
    have hc : Continuous fun p : X × Sph 0 => p.2.1 0 := by fun_prop
    rcases sph0_cases s with rfl | rfl
    · exact (hg.comp continuous_fst).continuousAt.congr ((hc.continuousAt.eventually
        (lt_mem_nhds (by simp [sphNorth]))).mono fun _ h => (if_pos (le_of_lt h)).symm)
    · exact (hf.comp continuous_fst).continuousAt.congr ((hc.continuousAt.eventually
        (gt_mem_nhds (by simp [sBase]))).mono fun _ (h : _ < 0) => (if_neg h.not_ge).symm)
private abbrev sph0GenBundle : KBundle (Sph 0) :=
  ⟨1, fun x => if 0 ≤ x.1 0 then 1 else 0, (cont_sph0_ite (X := Unit) continuous_const
    continuous_const).comp
      ((continuous_const (y := ())).prodMk continuous_id),
    fun _ => by dsimp; split_ifs <;> simp⟩
private lemma kGroup_prod_sph0_ext (u v : KGrp (X × Sph 0)) (hb : kMap ⟨(·, sBase 0), by
    fun_prop⟩ u = kMap ⟨(·, sBase 0), by fun_prop⟩ v) (hn : kMap ⟨(·, sphNorth 0), by fun_prop⟩ u
    = kMap ⟨(·, sphNorth 0), by fun_prop⟩ v) : u = v := by
  have teq {a b : ℕ} (h : a = b) : KIso (.triv X a) (.triv X b) := h ▸ .refl _
  obtain ⟨E, r, hE⟩ := kGroup_eq_kOf_sub_triv (u - v)
  have hside (s : Sph 0) (hs : kMap ⟨(·, s), by fun_prop⟩ u = kMap ⟨(·, s), by fun_prop⟩ v) :
      ∃ k, KIso ((E.pullback ⟨(·, s), by fun_prop⟩).dsum (.triv X k)) (.triv X (r + k)) :=
    (kOf_eq_iff.mp <| sub_eq_zero.mp <| by
      have h := (congr_arg (kMap ⟨(·, s), by fun_prop⟩) hE).symm
      rwa [map_sub, map_sub, hs, sub_self, kMap_kOf, kMap_kOf] at h).imp
      fun k hk => hk.trans (idemIso_triv_add X r k)
  obtain ⟨k₁, i₁⟩ := hside _ hb; obtain ⟨k₂, i₂⟩ := hside _ hn; let K := k₁ + k₂
  have pad {s a} (hi : KIso ((E.pullback ⟨(·, s), by fun_prop⟩).dsum (.triv X a))
      (.triv X (r + a))) (h : a ≤ K) :
      KIso ((E.pullback ⟨(·, s), by fun_prop⟩).dsum (.triv X K)) (.triv X (r + K)) :=
    (KIso.dsum (.refl _) ((teq (Nat.add_sub_of_le h).symm).trans (idemIso_triv_add X a
      _).symm)).trans ((idemIso_dsum_assoc ..).symm.trans
        ((hi.dsum (.refl _)).trans ((idemIso_triv_add X _ _).trans (teq (by omega)))))
  rcases pad i₁ (Nat.le_add_right ..) with ⟨a₁, b₁, ha₁, hb₁, pa₁, pb₁, ba₁, ab₁⟩
  rcases pad i₂ (Nat.le_add_left ..) with ⟨a₂, b₂, ha₂, hb₂, pa₂, pb₂, ba₂, ab₂⟩
  have hiso : KIso (E.dsum (.triv _ K)) (.triv _ (r + K)) :=
    ⟨fun p => if 0 ≤ p.2.1 0 then a₂ p.1 else a₁ p.1, fun p => if 0 ≤ p.2.1 0 then b₂ p.1 else b₁
     p.1, cont_sph0_ite ha₁ ha₂, cont_sph0_ite hb₁ hb₂,
      fun ⟨x, s⟩ => by have hn0 : ¬(0 : ℝ) ≤ (sBase 0).1 0 := by simp [sBase]
                       rcases sph0_cases s with rfl | rfl <;> [simpa [sphNorth] using pa₂ x;
                         (dsimp only; rw [if_neg hn0]; exact pa₁ x)],
      fun ⟨x, s⟩ => by have hn0 : ¬(0 : ℝ) ≤ (sBase 0).1 0 := by simp [sBase]
                       rcases sph0_cases s with rfl | rfl <;> [simpa [sphNorth] using pb₂ x;
                         (dsimp only; rw [if_neg hn0]; exact pb₁ x)],
      fun ⟨x, s⟩ => by have hn0 : ¬(0 : ℝ) ≤ (sBase 0).1 0 := by simp [sBase]
                       rcases sph0_cases s with rfl | rfl <;> [simpa [sphNorth] using ba₂ x;
                         (dsimp only; rw [if_neg hn0, if_neg hn0]; exact ba₁ x)],
      fun ⟨x, s⟩ => by have hn0 : ¬(0 : ℝ) ≤ (sBase 0).1 0 := by simp [sBase]
                       rcases sph0_cases s with rfl | rfl <;> [simpa [sphNorth] using ab₂ x;
                         (dsimp only; rw [if_neg hn0, if_neg hn0]; exact ab₁ x)]⟩
  exact sub_eq_zero.mp <| hE.trans <| sub_eq_zero.mpr <| add_right_cancel (b := kOf (.triv _ K)) <|
    (kOf_dsum ..).symm.trans ((kOf_iso hiso).trans (kOf_triv_add ..).symm)
private def kRedSph0Equiv : ℤ ≃+ KRed (Sph 0) (sBase 0) := by
  have hrk (s : Sph 0) : kRank s (kOf sph0GenBundle) = if 0 ≤ s.1 0 then 1 else 0 :=
    Int.cast_inj.mp <| (kUnitEquiv_kOf _).trans <| by
      dsimp [sph0GenBundle, KBundle.pullback, ptMap]; split_ifs <;> simp [Matrix.trace_one]
  have h0 : kRank (sBase 0) (kOf sph0GenBundle) = 0 := by simp [hrk, sBase]
  have h1 : kRank (sphNorth 0) (kOf sph0GenBundle) = 1 := by simp [hrk, sphNorth]
  let g : KRed (Sph 0) (sBase 0) := ⟨kOf sph0GenBundle, (mem_kRed_iff _ _).mpr h0⟩
  refine { toFun := (· • g), invFun := fun u => kRank (sphNorth 0) u.1
           map_add' := fun a b => add_smul a b g
           left_inv := fun z => by change kRank _ (z • g.1) = z; simp [g, h1]
           right_inv := fun u => Subtype.ext ?_ }
  have he := kGroup_prod_sph0_ext (X := Unit)
    (kMap pSnd (kRank (sphNorth 0) u.1 • g.1))
    (kMap pSnd u.1)
    (kUnitEquiv.injective <| by
      simp only [map_zsmul, kMap_comp, smul_eq_mul]
      exact (mul_eq_zero_of_right _ h0).trans ((mem_kRed_iff _ _).mp u.2).symm)
    (kUnitEquiv.injective <| by
      simp only [map_zsmul, kMap_comp, smul_eq_mul]
      exact (congr_arg (_ * ·) h1).trans (mul_one _))
  let j : C(Sph 0, Unit × Sph 0) := ⟨((), ·), continuous_const.prodMk continuous_id⟩
  simpa [kMap_comp, show pSnd.comp j = .id _ from rfl, kMap_id] using congr_arg (kMap j) he
private def kRedEvenEquiv : ∀ m : ℕ, ℤ ≃+ KRed (Sph (2 * m)) (sBase (2 * m))
  | 0 => kRedSph0Equiv
  | m + 1 => (kRedEvenEquiv m).trans (bottSphStep (2 * m))
private def bGen (m : ℕ) : KGrp (Sph (2 * m)) := (kRedEvenEquiv m 1).1
private lemma bGen_mem (m : ℕ) : bGen m ∈ KRed (Sph (2 * m)) (sBase (2 * m)) :=
  (kRedEvenEquiv m 1).2
private lemma kRedEvenEquiv_apply (m : ℕ) (d : ℤ) : (kRedEvenEquiv m d).1 = d • bGen m :=
  congr_arg Subtype.val (by simpa using map_zsmul (kRedEvenEquiv m) d 1)
private lemma kRed_even_zsmul (m : ℕ) {u : KGrp (Sph (2 * m))} (hu : u ∈ KRed (Sph (2 * m))
    (sBase (2 * m))) : ∃ d : ℤ, u = d • bGen m :=
  ⟨(kRedEvenEquiv m).symm ⟨u, hu⟩, (kRedEvenEquiv_apply m _ ▸ congr_arg Subtype.val ((kRedEvenEquiv
    m).apply_symm_apply ⟨u, hu⟩)).symm⟩
private lemma zsmul_bottGen_zero {m : ℕ} {d : ℤ} (h : d • bGen m = 0) : d = 0 :=
  (kRedEvenEquiv m).injective (a₂ := 0) <| Subtype.ext <| (kRedEvenEquiv_apply m d).trans (h.trans
    (congr_arg Subtype.val (map_zero (kRedEvenEquiv m)).symm))
private lemma bottGen_succ_pullback (m : ℕ) : kMap ((toCM (sphSm (2 * m) 2)).comp
      (smMap (sBase (2 * m)) (sBase 2))) (bGen (m + 1)) =
      kMap pFst (bGen m) * kMap ((toCM sph2ToS2).comp
          pSnd) hRed := by
  let e0 := smashHomeoCongr (.refl (Sph (2 * m))) sph2ToS2.symm (x₁ := sBase (2 * m))
    (y₁ := s2Pt) rfl (sph2ToS2.symm_apply_eq.mpr sph2HomeoS2_base.symm)
  let ef : C(Sph (2 * m + 2), _) :=
    ⟨(e0.trans (sphSm _ 2)).symm, (e0.trans (sphSm _ 2)).continuous_symm⟩
  change kMap _ (kMap ef (bottSm (sBase (2 * m)) (kRedEvenEquiv m 1)).1) = _
  rw [kMap_comp, show ef.comp _ = (smMap (sBase (2 * m)) s2Pt).comp ((ContinuousMap.id
      _).prodMap ⟨sph2ToS2,
        sph2ToS2.2⟩) from ext fun _ => by
          change e0.symm ((sphSm _ 2).symm (sphSm _ 2 _)) = _
          rw [(sphSm _ 2).symm_apply_apply]; rfl, ← kMap_comp,
    bottSmash_spec, map_mul, kMap_comp, kMap_comp]; rfl
private lemma psiP_bGen (a : ℕ) [Fact a.Prime] : ∀ m : ℕ, psiP a (bGen m) = (a : ℤ) ^ m •
    bGen m
  | 0 => by
      rw [show bGen 0 = kOf sph0GenBundle from one_zsmul _,
        psiP_of_rank1 a sph0GenBundle fun _ i j k l => by
          fin_cases i; fin_cases j; fin_cases k; fin_cases l; ring, pow_zero, one_smul]
      have hi : kOf sph0GenBundle * kOf sph0GenBundle = kOf sph0GenBundle :=
        (kOf_tmul ..).symm.trans <| kOf_iso <| .of_perm (finCongr (Nat.mul_one 1)) fun x i j
          =>
          by fin_cases i; fin_cases j
             change (sph0GenBundle.P x : Matrix _ _ ℂ) 0 0 = _ * _
             dsimp [sph0GenBundle]; split_ifs <;> simp
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : a.Prime).ne_zero
      exact Nat.rec (pow_one _) (fun _ ih => by rw [pow_succ, ih, hi]) k
  | m + 1 => by
      let eh := (smashHomeoCongr (.refl (Sph (2 * m))) sph2ToS2.symm (x₁ := sBase (2 * m))
        (y₁ := s2Pt) rfl (sph2ToS2.symm_apply_eq.mpr sph2HomeoS2_base.symm)).trans
        (sphSm (2 * m) 2)
      let ef : C(_, _) := ⟨eh.symm, eh.continuous_symm⟩
      change psiP a (kMap ef (bottSm _ ⟨bGen m, bGen_mem m⟩).1) = (a : ℤ) ^ (m + 1) • _
      rw [psiP_nat a ef, psiP_bottSm a, map_zsmul, show (⟨psiP a (bGen m), psiP_mem_kRed a
        (bGen_mem m)⟩ : KRed _ _) = (a : ℤ) ^ m • ⟨bGen m, bGen_mem m⟩ from Subtype.ext
        (psiP_bGen a m), map_zsmul, AddSubgroupClass.coe_zsmul, map_zsmul, smul_smul,
        pow_succ']; rfl
private lemma bGen_sq {m : ℕ} (hm : 1 ≤ m) : bGen m * bGen m = 0 := by
  rcases m with _ | k; · omega
  have hmem : bGen (k + 1) * bGen (k + 1) ∈ KRed _ (sBase _) := by
    rw [mem_kRed_pt, map_mul, (mem_kRed_pt _ _).mp (bGen_mem _), zero_mul]
  exact (kMap_homeo_zero (sphSm (2 * k) 2)).mp <|
    kMap_smMap_inj _ _ (kMap_kRed _ (sphSmash_base _ _) hmem) <| by
      rw [kMap_comp, map_mul, bottGen_succ_pullback, mul_mul_mul_comm, ← map_mul, ← map_mul,
        hopfRed_sq, map_zero, mul_zero]
private def sCast {k₁ k₂ : ℕ} (h : k₁ = k₂) : C(Sph k₁, Sph k₂) :=
  ⟨fun z => sMk (fun i => z.1 ⟨i.1, by omega⟩)
      (((finCongr (by omega : k₂ + 1 = k₁ + 1)).sum_comp (z.1 · ^ 2)).trans (sph_sq z)),
    (cEucMk fun _ => by fun_prop).subtype_mk _⟩
private lemma sCast_base {k₁ k₂ : ℕ} (h : k₁ = k₂) : sCast h (sBase k₁) = sBase k₂ := by
  subst h; exact sExt fun _ => rfl
private def sCastEqv {k₁ k₂ : ℕ} (h : k₁ = k₂) : Sph k₁ ≃ₜ Sph k₂ :=
  ⟨⟨sCast h, sCast h.symm, fun _ => sExt fun _ => rfl, fun _ => sExt fun _ => rfl⟩,
    (sCast h).2, (sCast h.symm).2⟩
private lemma bottGen_add_pull (a : ℕ) : ∀ b : ℕ, kMap ((sCast (by omega : 2 * a + 2 * b = 2 *
    (a + b))).comp
      ((⟨sphSm (2 * a) (2 * b), (sphSm (2 * a) (2 * b)).2⟩ : C(_, _)).comp (smMap
        (sBase (2 * a)) (sBase (2 * b))))) (bGen (a + b)) =
      kMap pFst (bGen a) * kMap pSnd (bGen b)
  | 0 => by
      have h0 (n) (g : C(Sph (2 * a), Sph (2 * n))) (hg : ∀ x, g x = sBase _) :
          kMap g (bGen n) = 0 := kMap_const0 g hg (bGen_mem n)
      refine kGroup_prod_sph0_ext _ _
        (by simp only [map_mul, kMap_comp]
            rw [h0 (a + 0) _ fun x => (congr_arg (sCast (by omega : 2 * a + 2 * 0 = 2 * (a + 0)))
              ((sphSmRaw_base x _).mpr (.inr rfl))).trans (sCast_base _),
              h0 0 _ fun _ => rfl, mul_zero]) ?_
      have hL (x : Sph (2 * a)) : sCast (by omega : 2 * a + 0 = 2 * (a + 0))
          (sphSmRaw (2 * a) 0 (x, sphNorth 0)) = x := sExt fun k => by
        change sphSmashCoord x (sphNorth 0) ⟨k.1, _⟩ = x.1 k
        dsimp [sphSmashCoord]; rw [show (sphNorth 0).1 0 = 1 from rfl,
          show 2 * (1 + x.1 0) + 2 * (1 + 1) - (1 + x.1 0) * (1 + 1) = 4 by ring]
        by_cases hk : k.1 = 0
        · rw [if_pos hk, if_neg (by norm_num), show k = 0 from Fin.ext hk]; ring
        · rw [if_neg hk, dif_pos (by omega)]; ring
      have h1 : kMap (ptMap (sphNorth 0)) (bGen 0) = 1 :=
        kUnitEquiv.injective ((kRedSph0Equiv.left_inv 1).trans (map_one kUnitEquiv).symm)
      rw [kMap_comp, show ((sCast (by omega : 2 * a + 2 * 0 = 2 * (a + 0))).comp
          ((⟨sphSm (2 * a) 0, (sphSm (2 * a) 0).2⟩ : C(_, _)).comp
            (smMap _ _))).comp ⟨(·, sphNorth 0), by fun_prop⟩ = .id _
          from ext hL,
        show bGen (a + 0) = bGen a from rfl, kMap_id, map_mul, kMap_comp,
        show pFst.comp _ = .id _ from rfl, kMap_id, kMap_comp,
        show pSnd.comp _ = (ptMap (sphNorth 0)).comp (.const (Sph (2 * a)) ()) from rfl,
        ← kMap_comp, h1, map_one, mul_one]
  | b + 1 => by
      have hsm2 {m k : ℕ} (hk : m + 1 = k) :
          kMap ((sCast (by omega : 2 * m + 2 = 2 * k)).comp (sphSmRaw (2 * m) 2))
            (bGen k) = kMap pFst (bGen m) *
              kMap pSnd (kMap (toCM sph2ToS2) hRed) := by
        subst hk; exact bottGen_succ_pullback m
      have hc {a₁ a₂ b₁ b₂} (ha : a₁ = a₂) (hb : b₁ = b₂) (u v l) :
          (sphSmRaw a₂ b₂ (sCast ha u, sCast hb v)).1 l =
            (sphSmRaw a₁ b₁ (u, v)).1 ⟨l.1, by omega⟩ := by subst ha hb; rfl
      have h0 (n) (g : C(Sph (2 * a), Sph (2 * n))) (hg : ∀ x, g x = sBase _) :
          kMap g (bGen n) = 0 := kMap_const0 g hg (bGen_mem n)
      obtain ⟨eb, heb0, hebm⟩ : ∃ eb : Smash (Sph (2 * b)) (Sph 2) (sBase (2 * b)) (sBase 2) ≃ₜ
          Sph (2 * (b + 1)), eb (smBase _ _) = sBase (2 * (b + 1)) ∧
            ∀ y z, eb (smMap _ _ (y, z)) = sCast (by omega) (sphSmRaw (2 * b) 2 (y, z)) :=
        ⟨(sphSm (2 * b) 2).trans (sCastEqv (by omega)),
          (congr_arg (sCast (by omega : 2 * b + 2 = 2 * (b + 1)))
            (sphSmash_base _ 2)).trans (sCast_base _), fun _ _ => rfl⟩
      refine sub_eq_zero.mp <| (kMap_homeo_zero ((Homeomorph.refl _).prodCongr eb)).mp <|
        kMap_prod_smash_inj (sBase (2 * a)) (sBase (2 * b)) (sBase 2)
          (by simp only [map_sub, map_mul, kMap_comp]
              have hab : 2 * a + 2 * (b + 1) = 2 * (a + (b + 1)) := by omega
              rw [h0 (a + (b + 1)) _ fun x => (congr_arg (sCast hab)
                  ((sphSmRaw_base x _).mpr (.inr heb0))).trans (sCast_base hab),
                h0 (b + 1) _ fun _ => heb0, mul_zero, sub_self]) ?_
      let eBi := toCM ((Homeomorph.refl (Sph (2 * a))).prodCongr eb)
      let qab := (sCast (by omega : 2 * a + 2 * b = 2 * (a + b))).comp (sphSmRaw _ _)
      let asc : C(Sph (2 * a) × (Sph (2 * b) × Sph 2), (Sph (2 * a) × Sph (2 * b)) × Sph 2) :=
        ⟨fun p => ((p.1, p.2.1), p.2.2), by fun_prop⟩
      have hcomm : (((sCast (by omega : 2 * a + 2 * (b + 1) = 2 * (a + (b + 1)))).comp
          ((⟨sphSm _ _, (sphSm _ _).2⟩ : C(_, _)).comp (smMap _ _))).comp
            eBi).comp ((ContinuousMap.id _).prodMap (smMap _ _)) =
          (((sCast (by omega : 2 * (a + b) + 2 = 2 * (a + (b + 1)))).comp
            (sphSmRaw _ 2)).comp (qab.prodMap (.id _))).comp asc :=
        ext fun ⟨x, y, z⟩ => sExt fun k =>
          (congr_arg (fun w => (sCast (by omega : 2 * a + 2 * (b + 1) = 2 * (a + (b + 1)))
            (sphSmRaw _ _ (x, w))).1 k) (hebm y z)).trans <|
          (hc rfl (by omega) x (sphSmRaw (2 * b) 2 (y, z)) _).trans <| (sphSmashRaw_assoc x y z
            _).symm.trans
              (hc (by omega : 2 * a + 2 * b = 2 * (a + b)) rfl
                (sphSmRaw (2 * a) (2 * b) (x, y)) z _).symm
      simp only [map_sub, map_mul, kMap_comp]
      rw [hcomm,  ← kMap_comp, ← kMap_comp, hsm2 (add_assoc a b 1), show (pSnd.comp eBi).comp
        ((ContinuousMap.id _).prodMap (smMap _ _)) =
            ((sCast (by omega : 2 * b + 2 = 2 * (b + 1))).comp (sphSmRaw (2 * b) 2)).comp
              pSnd from ext fun ⟨_, y, z⟩ => hebm y z,
        ← kMap_comp ((sCast (by omega : 2 * b + 2 = 2 * (b + 1))).comp
          (sphSmRaw (2 * b) 2)) pSnd, hsm2 rfl, map_mul, map_mul, kMap_comp, kMap_comp,
        show (pFst : C(_, _)).comp
          ((qab.prodMap (.id _)).comp asc) = qab.comp ⟨fun p => (p.1, p.2.1), by fun_prop⟩ from rfl,
        ← kMap_comp, show kMap qab (bGen (a + b)) = _ from bottGen_add_pull a b]
      simp only [map_mul, kMap_comp, mul_assoc]; exact sub_self _
private lemma sph_kMap_mem_kRed {m : ℕ} (hm : 1 ≤ m) (x₀ : X) (f : C(X, Sph (2 * m))) : kMap f
    (bGen m) ∈ KRed X x₀ := (mem_kRed_pt x₀ _).mpr <| (kMap_comp ..).trans <|
    kMap_eq_zero_of_avoid (by omega) _ (negSph _ (f x₀)) (fun _ h => by
      have : (f x₀).1 = 0 := PiLp.ext fun i =>
        add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp (congr_arg (·.1 i) h))
      simpa [this] using norm_eq_of_mem_sphere (f x₀)) (bGen_mem m)
private def kDeg {m : ℕ} (hm : 1 ≤ m) (f : C(Sph (2 * m), Sph (2 * m))) : ℤ :=
  (kRedEvenEquiv m).symm ⟨kMap f (bGen m), sph_kMap_mem_kRed hm (sBase _) f⟩
private lemma kDeg_spec {m : ℕ} (hm : 1 ≤ m) (f : C(Sph (2 * m), Sph (2 * m))) : kMap f (bGen m)
    = kDeg hm f • bGen m :=
  (congr_arg Subtype.val ((kRedEvenEquiv m).apply_symm_apply ⟨kMap f (bGen m), sph_kMap_mem_kRed
    hm _ f⟩)).symm.trans (kRedEvenEquiv_apply m _)
private lemma kDeg_eq_of {m : ℕ} (hm : 1 ≤ m) {f : C(Sph (2 * m), Sph (2 * m))} {d : ℤ} (h : kMap f
    (bGen m) = d • bGen m) : kDeg hm f = d :=
  sub_eq_zero.mp (zsmul_bottGen_zero (by rw [sub_smul, ← kDeg_spec hm, h, sub_self]))
private lemma kDeg_id {m : ℕ} (hm : 1 ≤ m) : kDeg hm (.id _) = 1 :=
  kDeg_eq_of hm ((kMap_id _ _).trans (one_smul _ _).symm)
private lemma kDeg_comp {m : ℕ} (hm : 1 ≤ m) (f g : C(Sph (2 * m), Sph (2 * m))) : kDeg hm (f.comp
    g) = kDeg hm f * kDeg hm g :=
  kDeg_eq_of hm (by rw [← kMap_comp, kDeg_spec hm f, map_zsmul, kDeg_spec hm g, smul_smul])
private lemma kDeg_hom {m : ℕ} (hm : 1 ≤ m) {f g : C(Sph (2 * m), Sph (2 * m))} (H : C(Sph (2
    * m) × I, Sph (2 * m))) (h0 : ∀ x, H (x, 0) = f x) (h1 : ∀ x, H (x, 1) = g x) : kDeg hm f = kDeg
    hm g := kDeg_eq_of hm ((kMap_hom H h0 h1 _).trans (kDeg_spec hm g))
private lemma kDeg_rf {m : ℕ} (hm : 1 ≤ m) (j : Fin (2 * m + 1)) : kDeg hm (rfCoord (2 * m)
    j) = -1 := by
  rcases m with _ | k; · omega
  have hlast : kDeg hm (rfCoord (2 * k + 2) (.last _)) = -1 := by
    let eT := (smashHomeoCongr (.refl (Sph (2 * k))) sph2ToS2.symm (x₁ := sBase (2 * k))
      (y₁ := s2Pt) rfl (sph2ToS2.symm_apply_eq.mpr sph2HomeoS2_base.symm)).trans
      (sphSm (2 * k) 2)
    let eTi := toCM eT.symm
    let sf := smMap2 (.id (Sph (2 * k))) conjS2 (x₁ := sBase _) (x₂ := sBase _)
      rfl conjS2_base
    have hcomm : eTi.comp (rfCoord (2 * k + 2) (.last _)) = sf.comp eTi :=
      ext <| eT.surjective.forall.mpr <| ind <| Sum.rec
        (fun ⟨x, y⟩ => eT.symm_apply_eq.mpr <| by
          change rfCoord _ _ (eT (smMap _ _ (x, y))) = eT (sf (eT.symm (eT (smMap _ _ (x,
            y)))))
          rw [eT.symm_apply_apply, show sf (smMap _ _ (x, y)) = smMap _ _ (x, conjS2 y) from
              rfl, show ∀ z, eT (smMap _ _ (x, z)) = sphSmRaw _ 2 (x, sph2ToS2.symm z) from
              fun _ => rfl, show conjS2 y = sph2ToS2 (rfCoord 2 2 (sph2ToS2.symm y))
              from (congr_arg conjS2 (sph2ToS2.apply_symm_apply y).symm).trans (by
                set z := sph2ToS2.symm y
                exact Subtype.ext (Prod.ext (Complex.ext (by simp [sph2ToS2, rfCoord, conjS2])
                  (by simp [sph2ToS2, rfCoord, conjS2]))
                  (by simp [sph2ToS2, rfCoord, conjS2])))]
          change _ = sphSmRaw _ 2 (x, sph2ToS2.symm (sph2ToS2 _))
          rw [sph2ToS2.symm_apply_apply]
          refine (sExt fun l => ?_).symm
          let y' := sph2ToS2.symm y; let j : Fin 2 := 1
          let l₂ : Fin (2 * k + 2 + 1) := ⟨2 * k + 2, by omega⟩
          have hne₂ (hc : l.1 ≠ 2 * k + 2) : l ≠ l₂ := fun e => hc (congr_arg Fin.val e)
          have hr0 : (rfCoord 2 j.succ y').1 0 = y'.1 0 := by
            simp [rfCoord, (Fin.succ_ne_zero j).symm]
          change sphSmashCoord x (rfCoord 2 j.succ y') l =
            if l = l₂ then -sphSmashCoord x y' l else sphSmashCoord x y' l
          by_cases hl0 : l.1 = 0
          · rw [if_neg (hne₂ (by omega))]; simp only [sphSmashCoord, hr0, hl0, ↓reduceIte]
          by_cases hle : l.1 ≤ 2 * k
          · rw [if_neg (hne₂ (by omega))]
            simp only [sphSmashCoord, hr0, hl0, ↓reduceIte, hle, ↓reduceDIte]
          simp only [sphSmashCoord, hr0, hl0, ↓reduceIte, hle, ↓reduceDIte]
          by_cases h : l = l₂
          · have he : (⟨l.1 - 2 * k, by omega⟩ : Fin 3) = j.succ :=
              Fin.ext (by have := congr_arg Fin.val h; dsimp [l₂, j] at *; omega)
            rw [if_pos h, show (rfCoord 2 j.succ y').1 ⟨l.1 - 2 * k, by omega⟩ =
              -y'.1 ⟨l.1 - 2 * k, by omega⟩ by simp [rfCoord, he]]; ring
          · have he : (⟨l.1 - 2 * k, by omega⟩ : Fin 3) ≠ j.succ := fun e =>
              h (Fin.ext (by have := congr_arg Fin.val e; dsimp [l₂, j] at *; omega))
            rw [if_neg h, show (rfCoord 2 j.succ y').1 ⟨l.1 - 2 * k, by omega⟩ =
              y'.1 ⟨l.1 - 2 * k, by omega⟩ by simp [rfCoord, he]])
        fun _ => eT.symm_apply_eq.mpr <| by
          change rfCoord _ _ (sBase _) = eT (sf (eT.symm (eT (smBase _ _))))
          rw [eT.symm_apply_apply]; exact sExt fun _ => by
            dsimp [rfCoord]; split_ifs with h
            · rw [h]; change -(if Fin.last (2 * k + 2) = 0 then (-1 : ℝ) else 0) =
                if Fin.last (2 * k + 2) = 0 then -1 else 0
              rw [if_neg Fin.last_pos.ne', neg_zero]
            · rfl
    refine kDeg_eq_of hm ?_; rw [neg_one_smul]
    have h1 := congr_arg (kMap eTi) (conj_bottSm (sBase (2 * k)) (kRedEvenEquiv k 1))
    change kMap eTi (kMap sf _) = kMap eTi (-_) at h1
    rwa [kMap_comp, ← hcomm, ← kMap_comp, map_neg] at h1
  by_cases hj : j = .last (2 * k + 2); · exact hj ▸ hlast
  obtain ⟨H₁, a0, a1⟩ := swapCoord_hom_refl (2 * k + 2) hj
  obtain ⟨H₂, b0, b1⟩ := swapCoord_hom_refl (2 * k + 2) (Ne.symm hj)
  exact (kDeg_hom hm H₂ b0 b1).trans <| (congr_arg (kDeg hm)
    (ext fun _ => sExt fun _ => by dsimp [swCoord]; rw [Equiv.swap_comm])).trans
    ((kDeg_hom hm H₁ a0 a1).symm.trans hlast)
private lemma kDeg_negSph {m : ℕ} (hm : 1 ≤ m) : kDeg hm (negSph (2 * m)) = -1 := by
  let pr (r : ℕ) : C(Sph (2 * m), Sph (2 * m)) :=
    ⟨fun x => sMk (fun i => if i.1 < r then -x.1 i else x.1 i)
        ((sum_congr rfl fun _ _ => by split_ifs <;> simp).trans (sph_sq x)),
     (cEucMk fun _ => by split_ifs <;> fun_prop).subtype_mk _⟩
  have hd (r : ℕ) (hr : r ≤ 2 * m + 1) : kDeg hm (pr r) = (-1) ^ r := by
    induction r with
    | zero => exact kDeg_id hm
    | succ r ih =>
      rw [show pr (r + 1) = (rfCoord (2 * m) ⟨r, hr⟩).comp (pr r) from
          ext fun _ => sExt fun _ => by
            dsimp [pr, rfCoord]; split_ifs <;> simp_all [Fin.ext_iff] <;> omega, kDeg_comp hm,
        kDeg_rf hm, ih (by omega), pow_succ']
  simpa [show pr (2 * m + 1) = negSph (2 * m) from ext fun _ => sExt fun i =>
    if_pos i.2, pow_add, pow_mul] using hd _ le_rfl
private def sSlice {k : ℕ} (x : Sph (k + 1)) : Sph k :=
  let r := sqrt (1 - x.1 (.last (k + 1)) ^ 2)
  if hr : r = 0 then sBase k else sMk (fun i => x.1 i.castSucc / r) (by
    simp only [div_pow, ← sum_div, show ∑ i : Fin (k + 1), x.1 i.castSucc ^ 2 =
      1 - x.1 (.last (k + 1)) ^ 2 by
      have hs := sph_sq x; rw [Fin.sum_univ_castSucc] at hs; linarith]
    rw [← sq_sqrt (sub_nonneg.mpr (sph_le1 x _)), div_self (pow_ne_zero 2 hr)])
private lemma continuous_mul_bdd {W : Type} [TopologicalSpace W] {r g : W → ℝ}
    (hr : Continuous r) (hg : ∀ w, r w ≠ 0 → ContinuousAt g w) (hb : ∀ w, |g w| ≤ 1) :
    Continuous fun w => r w * g w := continuous_iff_continuousAt.mpr fun w₀ => if h0 : r w₀ = 0 then
    Metric.tendsto_nhds.mpr fun ε hε =>
      Filter.Eventually.mono (Metric.tendsto_nhds.mp hr.continuousAt ε hε) fun w hw => by
        simpa [Real.dist_eq, h0, abs_mul] using (mul_le_of_le_one_right (abs_nonneg _) (hb
          w)).trans_lt
            (by simpa [Real.dist_eq, h0] using hw)
  else hr.continuousAt.mul (hg w₀ h0)
private def sFam {k : ℕ} (F : C(Z × Sph k, Sph k)) : C(Z × Sph (k + 1), Sph (k + 1)) :=
  ⟨fun p =>
    let s := p.2.1 (.last (k + 1))
    sMk (fun j => if hj : j.1 < k + 1
        then sqrt (1 - s ^ 2) * (F (p.1, sSlice p.2)).1 ⟨j.1, hj⟩ else s) (by
      have hs2 := sq_sqrt (sub_nonneg.mpr (sph_le1 p.2 (.last (k + 1))))
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta,
        Fin.val_last, lt_irrefl, mul_pow, ← mul_sum, sph_sq, mul_one]; linarith),
   (cEucMk fun j => by
     by_cases hj : j.1 < k + 1; swap; · simp only [dif_neg hj]; fun_prop
     simp only [dif_pos hj]; refine continuous_mul_bdd (by fun_prop) (fun ⟨z, x⟩ hr => ?_)
       fun _ => abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using sph_le1 _ _)
     have hrx : Continuous fun y : Sph (k + 1) => sqrt (1 - y.1 (.last _) ^ 2) := by fun_prop
     have hsl : ContinuousAt sSlice x :=
       Topology.IsInducing.subtypeVal.continuousAt_iff.mpr <| piLp_continuousAt_iff.mpr fun i =>
         (((by fun_prop : Continuous fun y : Sph (k + 1) => y.1 i.castSucc).continuousAt).div
           hrx.continuousAt hr).congr ((hrx.continuousAt.eventually_ne hr).mono fun y hy => by
             change _ = (sSlice y).1 i; simp [sSlice, hy])
     exact ((PiLp.continuous_apply 2 _ _).comp continuous_subtype_val).continuousAt.comp
       (F.2.continuousAt.comp (continuousAt_fst.prodMk (ContinuousAt.comp_of_eq hsl continuousAt_snd
       rfl)))).subtype_mk _⟩
private def uSusp {k : ℕ} (f : C(Sph k, Sph k)) : C(Sph (k + 1), Sph (k + 1)) :=
  (sFam (f.comp pSnd)).comp ⟨((), ·), by fun_prop⟩
private lemma freeSusp_last {k : ℕ} (f : C(Sph k, Sph k)) (x : Sph (k + 1)) : (uSusp f x).1
    (.last (k + 1)) = x.1 (.last (k + 1)) := dif_neg (lt_irrefl _)
private lemma freeSusp_castSucc {k : ℕ} (f : C(Sph k, Sph k)) (x : Sph (k + 1)) (i : Fin (k + 1))
    : (uSusp f x).1 i.castSucc =
      sqrt (1 - x.1 (.last (k + 1)) ^ 2) * (f (sSlice x)).1 i := dif_pos i.2
private lemma freeSusp_hom {k : ℕ} {f g : C(Sph k, Sph k)} (H : C(Sph k × I, Sph k)) (h0 :
    ∀ x, H (x, 0) = f x) (h1 : ∀ x, H (x, 1) = g x) : ∃ G : C(Sph (k + 1) × I, Sph (k + 1)),
      (∀ x, G (x, 0) = uSusp f x) ∧ ∀ x, G (x, 1) = uSusp g x :=
  ⟨(sFam (H.comp ⟨Prod.swap, continuous_swap⟩)).comp ⟨Prod.swap, continuous_swap⟩,
    fun _ => sExt <| Fin.lastCases (by simp [uSusp, sFam])
      fun _ => by simp [uSusp, sFam, pSnd, h0],
    fun _ => sExt <| Fin.lastCases (by simp [uSusp, sFam])
      fun _ => by simp [uSusp, sFam, pSnd, h1]⟩
private def ptSusp (b : ℕ) {k : ℕ} (f : C(Sph k, Sph k)) (hf : f (sBase k) = sBase k) :
    C(Sph (k + b), Sph (k + b)) :=
  (toCM (sphSm k b)).comp ((smMap2 f (.id _) hf rfl).comp
    (toCM (sphSm k b).symm))
private lemma ptSusp_raw (b : ℕ) {k : ℕ} (f : C(Sph k, Sph k)) (hf : f (sBase k) = sBase k)
    (x : Sph k) (y : Sph b) : ptSusp b f hf (sphSmRaw k b (x, y)) = sphSmRaw k b (f x, y)
    := congr_arg (sphSm k b) (congr_arg (smMap2 f (.id _) hf rfl) ((sphSm k
    b).symm_apply_apply (smMap _ _ (x, y))))
private lemma pointedSusp_base (b : ℕ) {k : ℕ} (f : C(Sph k, Sph k)) (hf : f (sBase k) = sBase
    k) : ptSusp b f hf (sBase (k + b)) = sBase (k + b) := by
  simpa [hf, (sphSmRaw_base _ _).mpr (.inl rfl)] using ptSusp_raw b f hf (sBase k)
    (sBase b)
private lemma freeSusp_hom_ptSusp {k : ℕ} (f : C(Sph k, Sph k)) (hf : f (sBase k) =
    sBase k) : ∃ H : C(Sph (k + 1) × I, Sph (k + 1)),
      (∀ z, H (z, 0) = uSusp f z) ∧ ∀ z, H (z, 1) = ptSusp 1 f hf z := by
  have h0b (hb : (uSusp f (sBase (k + 1))).1 +
      (ptSusp 1 f hf (sBase (k + 1))).1 = 0) : False := by
    have hl : (sBase (k + 1)).1 (.last (k + 1)) = 0 := by simp [sBase, Fin.last_pos.ne']
    have hs : sSlice (sBase (k + 1)) = sBase k := sExt fun i => by
      simp only [sSlice, hl]; rw [dif_neg (by norm_num)]
      change (if i.castSucc = 0 then (-1 : ℝ) else 0) / sqrt (1 - 0 ^ 2) = if i = 0 then -1 else 0
      by_cases hi : i = 0
      · subst hi; simp
      · have hi' : i.castSucc ≠ 0 := Fin.ne_of_val_ne (show i.1 ≠ 0 from Fin.val_ne_of_ne hi)
        simp [hi, hi']
    have h0 := congr_arg (fun v : EuclideanSpace ℝ _ => v (0 : Fin (k + 1)).castSucc) hb
    rw [PiLp.add_apply, PiLp.zero_apply, freeSusp_castSucc, pointedSusp_base, hl, hs, hf,
      Fin.castSucc_zero, show (sBase k).1 0 = -1 from rfl,
      show (sBase (k + 1)).1 0 = -1 from rfl] at h0; norm_num at h0
  obtain ⟨H, h0, h1⟩ := sph_geo_hom (f := uSusp f) (g := ptSusp 1 f hf) <|
    (sphSm k 1).surjective.forall.mpr <| ind <| Sum.rec (fun ⟨x, y⟩ hz => by
      change (uSusp f (sphSmRaw k 1 (x, y))).1 + (ptSusp 1 f hf (sphSmRaw k 1 (x,
        y))).1 = 0 at hz
      by_cases hxy : x = sBase k ∨ y = sBase 1
      · exact h0b ((sphSmRaw_base x y).mpr hxy ▸ hz)
      rcases not_or.mp hxy with ⟨hx, hy⟩
      let den (u : Sph k) := 2 * (1 + u.1 0) + 2 * (1 + y.1 0) - (1 + u.1 0) * (1 + y.1 0)
      have hden (u) : 0 < den u := by
        nlinarith [add1_pos_ne hy, sph_le1 u 0, sph_le1 y 0]
      have hzl (u) : (sphSmRaw k 1 (u, y)).1 (.last _) = 2 * (1 + u.1 0) * y.1 1 / den u := by
        dsimp [sphSmRaw, sphSmashCoord, den]; rw [dif_neg (by omega)]
        exact congr_arg (2 * _ * y.1 · / _) (Fin.ext (by dsimp; omega))
      have hlt := congr_arg (· (.last (k + 1))) hz
      simp only [PiLp.add_apply, PiLp.zero_apply, freeSusp_last, ptSusp_raw, hzl] at hlt
      have hc : 0 < 2 * (1 + x.1 0) / den x + 2 * (1 + (f x).1 0) / den (f x) :=
        add_pos_of_pos_of_nonneg (div_pos (by linarith [add1_pos_ne hx]) (hden x))
          (div_nonneg (by nlinarith [sph_le1 (f x) 0]) (hden (f x)).le)
      have hy1 : y.1 1 = 0 := (mul_eq_zero.mp
        (by linear_combination hlt : (2 * (1 + x.1 0) / den x + 2 * (1 + (f x).1 0) / den (f x)) *
          y.1 1 = 0)).resolve_left hc.ne'
      have hy0 : y.1 0 = 1 := by
        have := sph_sq y; rw [Fin.sum_univ_two, hy1] at this
        nlinarith [add1_pos_ne hy]
      have hzs (u : Sph k) (i : Fin (k + 1)) : (sphSmRaw k 1 (u, y)).1 i.castSucc = u.1 i := by
        change sphSmashCoord u y _ = _; dsimp [sphSmashCoord]
        rw [hy0, show 2 * (1 + u.1 0) + 2 * (1 + 1) - (1 + u.1 0) * (1 + 1) = 4 by ring]
        by_cases hi : i.1 = 0
        · rw [if_pos hi, if_neg (by norm_num), show i = 0 from Fin.ext hi]; ring
        · rw [if_neg hi, dif_pos (by omega)]; ring
      have hzl0 : (sphSmRaw k 1 (x, y)).1 (.last _) = 0 := by simp [hzl, hy1]
      have hfx (i) : (f x).1 i = 0 := by
        have hi := congr_arg (· i.castSucc) hz
        simp only [PiLp.add_apply, PiLp.zero_apply, freeSusp_castSucc, ptSusp_raw, hzl0, hzs
          (f x), show sSlice (sphSmRaw k 1 (x, y)) = x from
            sExt fun _ => by simp [sSlice, hzl0, hzs]] at hi; norm_num at hi; linarith
      simpa [hfx] using sph_sq (f x)) fun _ => h0b
  exact ⟨H, h0, h1⟩
private lemma kDeg_freeSusp_sq {m : ℕ} (hm : 1 ≤ m) (h : C(Sph (2 * m), Sph (2 * m))) : kDeg (by
    omega : 1 ≤ m + 1) (uSusp (uSusp h)) = kDeg hm h := by
  obtain ⟨R, hg, HR, hR0, hR1⟩ := sph_rot (by omega) (h (sBase (2 * m)))
  let g := R.comp h; let hpb := pointedSusp_base 1 g hg
  have hp2 : ptSusp 1 (ptSusp 1 g hg) hpb = ptSusp 2 g hg :=
    ext <| (sphSm _ 1).surjective.forall.mpr <| ind <| Sum.rec
      (fun ⟨w, y₂⟩ => by
        revert w; exact (sphSm _ 1).surjective.forall.mpr <| ind <| Sum.rec
          (fun ⟨x, y₁⟩ => by
            change ptSusp 1 _ hpb (sphSmRaw _ 1 (sphSmRaw _ 1 (x, y₁), y₂)) = ptSusp
              2 g hg (sphSmRaw _ 1 (sphSmRaw _ 1 (x, y₁), y₂))
            rw [ptSusp_raw, ptSusp_raw, sExt (sphSmashRaw_assoc (g x) y₁ y₂), sExt
              (sphSmashRaw_assoc x y₁ y₂), ptSusp_raw])
          fun _ => by
            change ptSusp 1 _ hpb (sphSmRaw _ 1 (sBase _, y₂)) = ptSusp 2 g hg
              (sphSmRaw _ 1 (sBase _, y₂))
            rw [(sphSmRaw_base _ y₂).mpr (.inl rfl), pointedSusp_base, pointedSusp_base])
      fun _ => (pointedSusp_base 1 _ hpb).trans (pointedSusp_base 2 g hg).symm
  obtain ⟨H₀, h00, h01⟩ := freeSusp_hom (f := g) (g := h)
    ⟨fun p => HR (h p.1, p.2), by fun_prop⟩ (fun x => hR0 (h x)) (fun x => hR1 (h x))
  obtain ⟨H₁, h10, h11⟩ := freeSusp_hom H₀ h00 h01
  obtain ⟨H₂, h20, h21⟩ := freeSusp_hom_ptSusp g hg
  obtain ⟨H₃, h30, h31⟩ := freeSusp_hom H₂ h20 h21
  obtain ⟨H₄, h40, h41⟩ := freeSusp_hom_ptSusp _ hpb; have h1 : 1 ≤ m + 1 := by omega
  rw [← kDeg_hom h1 H₁ h10 h11, kDeg_hom h1 H₃ h30 h31, kDeg_hom h1 H₄ h40 h41,
    hp2, ← kDeg_hom hm (f := g) (g := h) ⟨fun p => HR (h p.1, p.2), by fun_prop⟩
      (fun x => hR0 (h x)) (fun x => hR1 (h x))]
  let eS := sphSm (2 * m) 2
  obtain ⟨eT, heTm, heTb, hbott⟩ : ∃ eT : Smash (Sph (2 * m)) S2 (sBase (2 * m)) s2Pt ≃ₜ Sph (2
    * m + 2), (∀ a b, eT (smMap _ _ (a, b)) = eS (smMap _ _ (a, sph2ToS2.symm b))) ∧ eT
    (smBase _ _) = eS (smBase _ _) ∧ ∀ u : KRed _ (sBase (2 * m)), kMap (toCM eT.symm)
    (bottSm _ u).1 = (bottSphStep (2 * m) u).1 := ⟨(smashHomeoCongr (.refl _) sph2ToS2.symm
    rfl (sph2ToS2.symm_apply_eq.mpr sph2HomeoS2_base.symm)).trans eS, fun _ _ => rfl, rfl, fun _
    => rfl⟩
  let eTi := toCM eT.symm
  let sf := smMap2 g (.id S2) (y₁ := s2Pt) (y₂ := s2Pt) hg rfl
  have hsc : sf.comp eTi = eTi.comp (ptSusp 2 g hg) :=
    ext <| eS.surjective.forall.mpr <| ind <| Sum.rec (fun ⟨x, y⟩ => by
      have hs (a) : eT.symm (eS (smMap _ _ (a, y))) = smMap _ _ (a, sph2ToS2 y) :=
        eT.symm_apply_eq.mpr ((heTm a _).trans (by rw [sph2ToS2.symm_apply_apply])).symm
      change sf (eT.symm (eS (smMap _ _ (x, y)))) = eT.symm (ptSusp 2 g hg (eS (smMap _ _
        (x, y))))
      rw [hs x, show ptSusp 2 g hg (eS (smMap _ _ (x, y))) = eS (smMap _ _ (g x, y)) from
        ptSusp_raw 2 g hg x y, hs (g x)]; rfl) fun _ => by
      change sf (eT.symm (eS (smBase _ _))) = eT.symm (ptSusp 2 g hg (sBase _))
      rw [pointedSusp_base, ← sphSmash_base (2 * m) 2, eT.symm_apply_eq.mpr heTb.symm]; rfl
  have hnat := congr_arg (kMap eTi) <| show kMap (smMap2 g (.id S2) hg rfl)
      (bottSm _ (kRedEvenEquiv m 1)).1 = (bottSm _ ⟨kMap g (kRedEvenEquiv m 1).1,
        kMap_kRed g hg (kRedEvenEquiv m 1).2⟩).1 from
    sub_eq_zero.mp <| kMap_smMap_inj _ s2Pt
      (Submodule.sub_mem _ (kMap_kRed _ rfl (bottSm _ _).2) (bottSm _ _).2) <| by
        refine (map_sub (kMap (smMap _ s2Pt)) _ _).trans (sub_eq_zero.mpr <|
          (kMap_comp (smMap2 g (.id S2) hg rfl) (smMap _ s2Pt) _).trans ?_)
        change kMap ((smMap _ s2Pt).comp (g.prodMap (.id S2))) _ = _
        rw [← kMap_comp, bottSmash_spec, bottSmash_spec, map_mul, kMap_comp, kMap_comp]
        exact congr_arg₂ _ (kMap_comp g (pFst (Y := S2)) _).symm rfl
  change kMap eTi (kMap sf _) = _ at hnat; dsimp only [eTi] at hnat hsc
  rw [show (⟨kMap g (kRedEvenEquiv m 1).1, _⟩ : KRed _ _) = kDeg hm g • kRedEvenEquiv m 1 from
    Subtype.ext (kDeg_spec hm g), map_zsmul, AddSubgroupClass.coe_zsmul, map_zsmul, hbott,
    kMap_comp, hsc, ← kMap_comp, hbott] at hnat
  exact kDeg_eq_of h1 hnat
private lemma two_pow_dvd_sub : ∀ {m : ℕ}, 1 ≤ m → (2 : ℤ) ^ m ∣ (3 : ℤ) ^ m - 1 → m =
    1 ∨ m = 2 ∨ m = 4 := by
  have hm (b M : ℤ) (hM : 1 < M) (hb : b % M = 1) (n : ℕ) : b ^ n % M = 1 := Nat.rec
    (by simpa using Int.emod_eq_of_lt zero_le_one hM) (fun _ ih => by
      rw [pow_succ, Int.mul_emod, ih, hb, one_mul]; exact Int.emod_eq_of_lt zero_le_one hM) n
  intro m; induction m using Nat.strongRecOn with | ind m ih => ?_
  intro h1 hd; rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
    · have ha : ((3 : ℤ) ^ (2 * l) + 1) % 4 = 2 := by
        rw [pow_mul]; have := hm 9 4 (by omega) rfl l; norm_num; omega
      set a : ℤ := 3 ^ (2 * l)
      have h2 : (2 : ℤ) ^ (2 * l) ∣ a - 1 := (pow_dvd_pow 2 (by omega : 2 * l ≤ 4 * l - 1)).trans <|
        (IsCoprime.pow_left ⟨(a + 1) / 4 + 1, -1, by omega⟩ :
          IsCoprime ((2 : ℤ) ^ (4 * l - 1)) ((a + 1) / 2)).dvd_of_dvd_mul_right <|
        (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp <| by
          have hsq : (a - 1) * (a + 1) = (3 : ℤ) ^ (2 * (2 * l)) - 1 := by
            have : (3 : ℤ) ^ (2 * (2 * l)) = a ^ 2 := by
              dsimp only [a]; rw [← pow_mul, show 2 * l * 2 = 2 * (2 * l) by ring]
            rw [this]; ring
          have hed : 2 * ((a + 1) / 2) = a + 1 := Int.mul_ediv_cancel' (by omega)
          rw [← pow_succ', show 4 * l - 1 + 1 = 2 * (2 * l) by omega, mul_left_comm 2 (a - 1),
            ← mul_assoc, hed, hsq]
          exact (show 2 * (2 * l) = 2 * 2 * l by ring) ▸ hd
      rcases ih (2 * l) (by omega) (by omega) h2 with h | h | h; · omega
      · exact .inr (.inr (by omega))
      · exact absurd (show (2 : ℤ) ^ 8 ∣ 3 ^ 8 - 1 by rwa [show 2 * (2 * l) = 8 by omega] at hd)
          (by norm_num)
    · by_cases hl : l = 0; · exact .inr (.inl (by omega))
      rcases (pow_dvd_pow 2 (by omega : 4 ≤ 2 * (2 * l + 1))).trans hd with ⟨_, hq⟩
      rw [show 2 * (2 * l + 1) = 4 * l + 2 by ring, pow_add, pow_mul] at hq
      have := hm 81 16 (by omega) rfl l; norm_num at hq; omega
  · by_cases hk : k = 0; · exact .inl (by omega)
    rcases (pow_dvd_pow 2 (by omega : 2 ≤ 2 * k + 1)).trans hd with ⟨_, hq⟩
    rw [pow_add, pow_one, pow_mul] at hq; have := hm 9 4 (by omega) rfl k; norm_num at hq; omega

/-! ### Two-Cell Hopf Complex `S^{2m} ∪_{H(g)} D^{4m}` and the Adams--Atiyah Endgame -/

private abbrev EDisk (k : ℕ) : Type := Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1
private instance (k : ℕ) : CompactSpace (EDisk k) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
private lemma eDisk_le {k : ℕ} (u : EDisk k) : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
private lemma in_eDisk {k : ℕ} {v : EuclideanSpace ℝ (Fin k)} (h : ‖v‖ ≤ 1) : v ∈ Metric.closedBall
    (0 : EuclideanSpace ℝ (Fin k)) 1 := by simpa using h
private def dBdry (k : ℕ) : Set (EDisk k) := {u | ‖u.1‖ = 1}
private def diskCol (k : ℕ) : C(EDisk k, Sph k) :=
  ⟨fun u => sMk (Fin.cases (1 - 2 * ‖u.1‖ ^ 2)
      fun i => 2 * sqrt (1 - ‖u.1‖ ^ 2) * u.1 i) (by
      have : ‖u.1‖ ^ 2 ≤ 1 := by nlinarith [eDisk_le u, norm_nonneg u.1]
      rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ, mul_pow, ← mul_sum,
        ← euc_sq, sq_sqrt (by linarith : 0 ≤ 1 - ‖u.1‖ ^ 2)]; ring),
   (cEucMk <| Fin.cases (by simp only [Fin.cases_zero]; fun_prop)
      fun _ => by simp only [Fin.cases_succ]; fun_prop).subtype_mk _⟩
private lemma diskCol_eq_base_iff {k : ℕ} (u : EDisk k) : diskCol k u = sBase k ↔
    u ∈ dBdry k :=
  (sph_eq_base_iff _).trans ⟨fun h => by
      change 1 - 2 * ‖u.1‖ ^ 2 = -1 at h; change ‖u.1‖ = 1; nlinarith [norm_nonneg u.1],
    fun (h : ‖u.1‖ = 1) => by change 1 - 2 * ‖u.1‖ ^ 2 = -1; rw [h]; ring⟩
private def dColHomeo (k : ℕ) : ColPt (EDisk k) (dBdry k) ≃ₜ Sph k :=
  collapseHomeo (isClosed_eq continuous_subtype_val.norm continuous_const) (diskCol k)
    (sBase k) diskCol_eq_base_iff
    (fun z hz => by
      have h0 := add1_pos_ne hz; have h1 := sph_le1 z 0
      let c := sqrt (2 * (1 + z.1 0)); have hc : 0 < c := sqrt_pos.mpr (by linarith)
      let v := eMk fun j : Fin k => z.1 j.succ / c
      have hnv : ‖v‖ ^ 2 = (1 - z.1 0) / 2 := by
        simp only [euc_sq, v, div_pow, ← sum_div, sph_tail_sq, c,
          sq_sqrt (by linarith : 0 ≤ 2 * (1 + z.1 0))]; field_simp [h0.ne']; ring
      refine ⟨⟨v, in_eDisk (by nlinarith [norm_nonneg v])⟩, sExt <|
        Fin.cases (by change 1 - 2 * ‖v‖ ^ 2 = _; linarith) fun j => ?_⟩
      change 2 * sqrt (1 - ‖v‖ ^ 2) * (z.1 j.succ / c) = z.1 j.succ
      rw [show 2 * sqrt (1 - ‖v‖ ^ 2) = c from (sq_eq_sq₀ (by positivity) hc.le).mp
        (by rw [hnv, mul_pow, sq_sqrt (by linarith), sq_sqrt (by linarith)]; ring),
        mul_div_cancel₀ _ hc.ne'])
    fun u v hu he => Subtype.ext <| PiLp.ext fun j => by
      have hns : ‖u.1‖ ^ 2 = ‖v.1‖ ^ 2 := by
        linarith [show 1 - 2 * ‖u.1‖ ^ 2 = 1 - 2 * ‖v.1‖ ^ 2 from congr_arg (·.1 0) he]
      have hp : 0 < 2 * sqrt (1 - ‖v.1‖ ^ 2) := mul_pos two_pos <| sqrt_pos.mpr <|
        by nlinarith [(eDisk_le u).lt_of_ne hu, norm_nonneg u.1]
      exact mul_left_cancel₀ hp.ne'
        (by simpa [diskCol, hns] using congr_arg (·.1 j.succ) he)
private def hBdry (n : ℕ) : Set (EDisk n × EDisk n) := {w | max ‖w.1.1‖ ‖w.2.1‖ = 1}
private lemma isClosed_bdry (n : ℕ) : IsClosed (hBdry n) :=
  isClosed_eq (by fun_prop) continuous_const
private def hopfRadProj {n : ℕ} (w : EDisk n × EDisk n) (hw : 0 < max ‖w.1.1‖ ‖w.2.1‖) : hBdry n
    :=
  let r := max ‖w.1.1‖ ‖w.2.1‖
  have hm {v : EuclideanSpace ℝ (Fin n)} (h : ‖v‖ ≤ r) : ‖r⁻¹ • v‖ ≤ 1 := by
    rwa [norm_smul, norm_inv, norm_of_nonneg hw.le, inv_mul_le_one₀ hw]
  ⟨(⟨r⁻¹ • w.1.1, in_eDisk (hm (le_max_left ..))⟩,
    ⟨r⁻¹ • w.2.1, in_eDisk (hm (le_max_right ..))⟩), by
    change max ‖r⁻¹ • w.1.1‖ ‖r⁻¹ • w.2.1‖ = 1
    rw [norm_smul, norm_smul, norm_inv, norm_of_nonneg hw.le,
      ← mul_max_of_nonneg _ _ (inv_nonneg.mpr hw.le)]; exact inv_mul_cancel₀ hw.ne'⟩
private lemma hopfBdry_kMap_zero {m : ℕ} (hm : 1 ≤ m) (att : C(hBdry (2 * m), Sph (2 * m))) :
    kMap att (bGen m) = 0 := by
  let S := Sph (2 * (2 * m - 1) + 1)
  let nr (w : hBdry (2 * m)) := sqrt (‖w.1.1.1‖ ^ 2 + ‖w.1.2.1‖ ^ 2)
  have hnr (w) : 0 < nr w := sqrt_pos.mpr <|
    ((max_choice ‖w.1.1.1‖ ‖w.1.2.1‖).imp (·.symm.trans w.2) (·.symm.trans w.2)).elim
      (fun h => by nlinarith [sq_nonneg ‖w.1.2.1‖]) fun h => by nlinarith [sq_nonneg ‖w.1.1.1‖]
  have hN : 2 * m + 2 * m = 2 * (2 * m - 1) + 2 := by omega
  have hcat (u v : EuclideanSpace ℝ (Fin (2 * m))) :
      (∑ i : Fin (2 * (2 * m - 1) + 2), (if h : i.1 < 2 * m then u ⟨i.1, h⟩
        else v ⟨i.1 - 2 * m,
          Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (i.2.trans_eq hN.symm)⟩) ^ 2) =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [euc_sq, euc_sq, ← (finCongr hN).sum_comp, Fin.sum_univ_add]
    exact congr_arg₂ _ (sum_congr rfl fun i _ => by simp [i.2])
      (sum_congr rfl fun _ _ => by simp)
  let fr : C(hBdry (2 * m), S) := ⟨fun w => sMk (fun i => (nr w)⁻¹ *
      if h : i.1 < 2 * m then w.1.1.1 ⟨i.1, h⟩ else w.1.2.1 ⟨i.1 - 2 * m, by omega⟩)
      (by have hp : 0 < ‖w.1.1.1‖ ^ 2 + ‖w.1.2.1‖ ^ 2 := sqrt_pos.mp (hnr w)
          simp only [mul_pow, ← mul_sum, hcat, nr, inv_pow, sq_sqrt hp.le]
          exact inv_mul_cancel₀ hp.ne'),
    (cEucMk fun _ => ((by fun_prop : Continuous nr).inv₀ fun w => (hnr w).ne').mul
      (by split_ifs <;> fun_prop)).subtype_mk _⟩
  let u1 (z : S) := eMk fun i : Fin (2 * m) => z.1 ⟨i.1, by omega⟩
  let u2 (z : S) := eMk fun i : Fin (2 * m) => z.1 ⟨2 * m + i.1, by omega⟩
  have hmp (z : S) : 0 < max ‖u1 z‖ ‖u2 z‖ ∧ ‖u1 z‖ ≤ 1 ∧ ‖u2 z‖ ≤ 1 := by
    have hz : ‖u1 z‖ ^ 2 + ‖u2 z‖ ^ 2 = 1 := (hcat (u1 z) (u2 z)).symm.trans <|
      (sum_congr rfl fun i _ => by
        by_cases h : i.1 < 2 * m; · simp [h, u1]
        simp only [dif_neg h, u2]
        exact congr_arg (z.1 · ^ 2) (Fin.ext (by dsimp; omega))).trans (sph_sq z)
    have h01 := le_max_left ‖u1 z‖ ‖u2 z‖; have h02 := le_max_right ‖u1 z‖ ‖u2 z‖
    refine ⟨lt_of_not_ge fun h => by nlinarith [norm_nonneg (u1 z), norm_nonneg (u2 z)],
      by nlinarith [sq_nonneg ‖u2 z‖, norm_nonneg (u1 z)],
      by nlinarith [sq_nonneg ‖u1 z‖, norm_nonneg (u2 z)]⟩
  let bk : C(S, hBdry (2 * m)) := ⟨fun z => hopfRadProj (⟨u1 z, in_eDisk (hmp z).2.1⟩,
      ⟨u2 z, in_eDisk (hmp z).2.2⟩) (hmp z).1, by
    have h1 : Continuous u1 := cEucMk fun i =>
      (PiLp.continuous_apply 2 _ (⟨i.1, by omega⟩ : Fin (2 * (2 * m - 1) + 2))).comp
        continuous_subtype_val
    have h2 : Continuous u2 := cEucMk fun i =>
      (PiLp.continuous_apply 2 _ (⟨2 * m + i.1, by omega⟩ : Fin (2 * (2 * m - 1) + 2))).comp
        continuous_subtype_val
    have hi := (h1.norm.max h2.norm).inv₀ fun z => (hmp z).1.ne'
    exact (((hi.smul h1).subtype_mk _).prodMk ((hi.smul h2).subtype_mk _)).subtype_mk _⟩
  have hbf : bk.comp fr = .id _ := ext fun w => by
    have e1 : u1 (fr w) = (nr w)⁻¹ • w.1.1.1 := PiLp.ext fun i => by simp [u1, fr, i.2]
    have e2 : u2 (fr w) = (nr w)⁻¹ • w.1.2.1 := PiLp.ext fun _ => by simp [u2, fr]
    have em : max ‖u1 (fr w)‖ ‖u2 (fr w)‖ = (nr w)⁻¹ := by
      simp [e1, e2, norm_smul, abs_of_pos (hnr w), ← mul_max_of_nonneg _ _ (inv_nonneg.mpr (hnr
        w).le), show max ‖w.1.1.1‖ ‖w.1.2.1‖ = 1 from w.2]
    exact Subtype.ext (Prod.ext
      (Subtype.ext (by change (max ‖u1 (fr w)‖ ‖u2 (fr w)‖)⁻¹ • u1 (fr w) = w.1.1.1
                       rw [em, e1, inv_inv, smul_smul, mul_inv_cancel₀ (hnr w).ne', one_smul]))
      (Subtype.ext (by change (max ‖u1 (fr w)‖ ‖u2 (fr w)‖)⁻¹ • u2 (fr w) = w.1.2.1
                       rw [em, e2, inv_inv, smul_smul, mul_inv_cancel₀ (hnr w).ne', one_smul])))
  rw [← kMap_id (X := hBdry (2 * m)) (kMap att _), ← hbf, ← kMap_comp, kMap_comp att bk,
    kRed_odd (2 * m - 1) (sph_kMap_mem_kRed (by omega) (sBase _) _), map_zero]
private def hopfProdHomeo (n : ℕ) : ColPt (EDisk n × EDisk n) (hBdry n) ≃ₜ Sph (n +
    n) :=
  let dc := diskCol n; let dch := dColHomeo n
  have hB {w : EDisk n × EDisk n} : w ∈ hBdry n ↔ ‖w.1.1‖ = 1 ∨ ‖w.2.1‖ = 1 :=
    ⟨fun h => (max_choice ‖w.1.1‖ ‖w.2.1‖).imp (·.symm.trans h) (·.symm.trans h), fun h => h.elim
     (fun e => (max_eq_left (e.symm ▸ eDisk_le w.2)).trans e)
       fun e => (max_eq_right (e.symm ▸ eDisk_le w.1)).trans e⟩
  collapseHomeo (isClosed_bdry n) ((sphSmRaw n n).comp (dc.prodMap dc)) (sBase _) (fun w =>
    (sphSmRaw_base ..).trans
      ((or_congr (diskCol_eq_base_iff _) (diskCol_eq_base_iff _)).trans hB.symm))
    (fun z hz => by
      obtain ⟨q, rfl⟩ := (sphSm n n).surjective z
      rcases Quotient.exists_rep q with ⟨⟨x, y⟩ | ⟨⟩, rfl⟩; swap; · exact (hz rfl).elim
      obtain ⟨q₁, rfl⟩ := dch.surjective x; obtain ⟨q₂, rfl⟩ := dch.surjective y
      rcases Quotient.exists_rep q₁ with ⟨u | ⟨⟩, rfl⟩ <;>
        rcases Quotient.exists_rep q₂ with ⟨v | ⟨⟩, rfl⟩
      exacts [⟨(u, v), rfl⟩, (hz ((sphSmRaw_base ..).mpr (.inr rfl))).elim, (hz
        ((sphSmRaw_base ..).mpr (.inl rfl))).elim, (hz ((sphSmRaw_base ..).mpr
        (.inl rfl))).elim])
    fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h1 he => by
      rcases not_or.mp (mt hB.mpr h1) with ⟨hu, hv⟩
      have inj {a b : EDisk n} (ha : ‖a.1‖ ≠ 1) (e : dc a = dc b) : a = b := by
        rcases Quotient.exact (dch.injective (a₁ := cMap _ _ a) (a₂ := cMap _ _ b) e)
          with e' | ⟨h', _⟩
        exacts [Sum.inl.inj e',
          (ha (by rcases h' with ⟨_, m, e⟩ | e; exacts [Sum.inl.inj e ▸ m, by cases e])).elim]
      rcases Quotient.exact ((sphSm n n).injective (a₁ := smMap _ _ (dc u₁, dc v₁)) (a₂
        := smMap _ _ (dc u₂, dc v₂)) he)
        with h | ⟨ha, _⟩
      · obtain ⟨hx, hy⟩ := Prod.mk.inj (Sum.inl.inj h); exact Prod.ext (inj hu hx) (inj hv hy)
      · exact (mem_wedge_iff.mp (cEq_iff.mp (sound (.inr ⟨ha, .inr rfl⟩)))).elim
          (fun h => (hu ((diskCol_eq_base_iff u₁).mp h)).elim)
          fun h => (hv ((diskCol_eq_base_iff v₁).mp h)).elim
private def eVecToSph {m : ℕ} (hm : 1 ≤ m) (v : EuclideanSpace ℝ (Fin (2 * m))) (hv : ‖v‖ ≠ 0) : Sph
    (2 * m - 1) :=
  sMk (fun i => ‖v‖⁻¹ * v ⟨i.1, by omega⟩) (by
    simp only [mul_pow, ← mul_sum, inv_pow]
    rw [show (∑ i : Fin (2 * m - 1 + 1), v ⟨i.1, by omega⟩ ^ 2) = ∑ j : Fin (2 * m), v j ^ 2 from
      Equiv.sum_comp (finCongr (by omega)) (v · ^ 2), ← euc_sq]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hv))
private def hAtt {m : ℕ} (hm : 1 ≤ m) (g : C(Sph (2 * m - 1) × Sph (2 * m - 1), Sph (2 * m - 1)))
    : C(hBdry (2 * m), Sph (2 * m)) := ⟨fun w =>
    let a := ‖w.1.1.1‖; let b := ‖w.1.2.1‖; let t := b ^ 2 - a ^ 2
    sMk (fun j => if hj : j.1 < 2 * m then
        if h0 : a = 0 ∨ b = 0 then 0 else sqrt (1 - t ^ 2) * (g (eVecToSph hm w.1.1.1 (not_or.mp
          h0).1,
            eVecToSph hm w.1.2.1 (not_or.mp h0).2)).1 ⟨j.1, by omega⟩ else t) (by
      have hab : a = 1 ∨ b = 1 := (max_choice a b).imp (·.symm.trans w.2) (·.symm.trans w.2)
      have ha2 : a ^ 2 ≤ 1 := by nlinarith [eDisk_le w.1.1, norm_nonneg w.1.1.1]
      have hb2 : b ^ 2 ≤ 1 := by nlinarith [eDisk_le w.1.2, norm_nonneg w.1.2.1]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b]
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last,
        lt_irrefl]
      by_cases h0 : a = 0 ∨ b = 0
      · rcases h0 with h | h <;> rcases hab with h1 | h1 <;> simp [h, h1, t] <;>
          nlinarith [sq_nonneg a, sq_nonneg b]
      · simp only [dif_neg h0, mul_pow, ← mul_sum, sq_sqrt (sub_nonneg.mpr ht2)]
        rw [show (∑ i : Fin (2 * m), (g _).1 ⟨i.1, by omega⟩ ^ 2) = _ from
          Equiv.sum_comp (finCongr (by omega : 2 * m = 2 * m - 1 + 1)) ((g _).1 · ^ 2), sph_sq]
        ring),
   (cEucMk fun j : Fin (2 * m + 1) => by
     by_cases hj : j.1 < 2 * m; swap; · simp only [dif_neg hj]; fun_prop
     simp only [dif_pos hj]
     let fn (w : hBdry (2 * m)) : ℝ := if h0 : ‖w.1.1.1‖ = 0 ∨ ‖w.1.2.1‖ = 0 then 0
       else (g (eVecToSph hm w.1.1.1 (not_or.mp h0).1,
         eVecToSph hm w.1.2.1 (not_or.mp h0).2)).1 ⟨j.1, by omega⟩
     have hfb (w) : |fn w| ≤ 1 := by
       dsimp only [fn]; split_ifs with h0; · simp
       exact abs_le_one_iff_mul_self_le_one.mpr (by
         simpa [sq] using sph_le1 (g (eVecToSph hm w.1.1.1 (not_or.mp h0).1,
           eVecToSph hm w.1.2.1 (not_or.mp h0).2)) ⟨j.1, by omega⟩)
     refine (continuous_mul_bdd (r := fun w : hBdry (2 * m) =>
       sqrt (1 - (‖w.1.2.1‖ ^ 2 - ‖w.1.1.1‖ ^ 2) ^ 2)) (g := fn) (by fun_prop) (fun w hr => ?_)
       hfb).congr fun _ => by dsimp [fn]; split_ifs <;> simp
     have h0 : ‖w.1.1.1‖ ≠ 0 ∧ ‖w.1.2.1‖ ≠ 0 := not_or.mp fun h => hr <| by
       rcases (max_choice ‖w.1.1.1‖ ‖w.1.2.1‖).imp (·.symm.trans w.2) (·.symm.trans w.2)
         with h1 | h1 <;> rcases h with h2 | h2 <;> simp_all
     have hev {f : hBdry (2 * m) → EuclideanSpace ℝ (Fin (2 * m))} (hf : Continuous f)
         (hn : ‖f w‖ ≠ 0) : ContinuousAt (fun x => if h : ‖f x‖ = 0 then sBase _ else eVecToSph hm
           (f x) h) w :=
       Topology.IsInducing.subtypeVal.continuousAt_iff.mpr <| piLp_continuousAt_iff.mpr fun i =>
         have hi : i.1 < 2 * m := by omega
         ((hf.norm.continuousAt.inv₀ hn).mul ((PiLp.continuous_apply 2 (fun _ => ℝ) ⟨i.1, hi⟩).comp
           hf).continuousAt).congr
           ((hf.norm.continuousAt.eventually_ne hn).mono fun _ hx => by
             change ‖f _‖⁻¹ * (f _) ⟨i.1, hi⟩ = (if h : ‖f _‖ = 0 then sBase _ else eVecToSph hm
               (f _) h).1 i
             rw [dif_neg hx]; rfl)
     have h1 : Continuous fun x : hBdry (2 * m) => x.1.1.1 := by fun_prop
     have h2 : Continuous fun x : hBdry (2 * m) => x.1.2.1 := by fun_prop
     have hj' : j.1 < 2 * m - 1 + 1 := by omega
     exact (((PiLp.continuous_apply 2 _ ⟨j.1, hj'⟩).comp continuous_subtype_val).continuousAt.comp
       (g.2.continuousAt.comp ((hev h1 h0.1).prodMk (hev h2 h0.2)))).congr
       (((h1.norm.continuousAt.eventually_ne h0.1).and
         (h2.norm.continuousAt.eventually_ne h0.2)).mono fun _ hx => by
           dsimp only [Function.comp_apply, fn]
           rw [dif_neg (not_or.mpr hx), dif_neg hx.1, dif_neg hx.2]; rfl)).subtype_mk _⟩
private def attachKey {X C : Type} (r : C → ℝ) (att : {w : C | r w = 1} → X) : X ⊕ C → X ⊕ C
  | .inl x => .inl x
  | .inr w => by classical exact if h : r w = 1 then .inl (att ⟨w, h⟩) else .inr w
private def attachSetoid {X C : Type} (r : C → ℝ) (att : {w : C | r w = 1} → X) : Setoid (X ⊕ C) :=
  ⟨fun a b => attachKey r att a = attachKey r att b, fun _ => rfl, Eq.symm, Eq.trans⟩
private abbrev AttSpace {X C : Type} [TopologicalSpace X] [TopologicalSpace C] (r : C(C, ℝ))
    (att : C({w : C | r w = 1}, X)) : Type := Quotient (attachSetoid r att)
private instance {X C : Type} [TopologicalSpace X] [TopologicalSpace C] (r : C(C, ℝ))
    (att : C({w : C | r w = 1}, X)) : TopologicalSpace (AttSpace r att) :=
  inferInstanceAs (TopologicalSpace (Quotient (attachSetoid r att)))
private instance {X C : Type} [TopologicalSpace X] [TopologicalSpace C] [CompactSpace X]
    [CompactSpace C] (r : C(C, ℝ)) (att : C({w : C | r w = 1}, X)) :
    CompactSpace (AttSpace r att) := Quotient.compactSpace
private def attLift {X C Y : Type} [TopologicalSpace X] [TopologicalSpace C]
    [TopologicalSpace Y] {r : C(C, ℝ)} {att : C({w : C | r w = 1}, X)}
    (fx : C(X, Y)) (fc : C(C, Y)) (h : ∀ w : {w : C | r w = 1}, fc w.1 = fx (att w)) :
    C(AttSpace r att, Y) :=
  have hk (u) : Sum.elim fx fc u = Sum.elim fx fc (attachKey r att u) := by
    classical cases u; · rfl
    dsimp [attachKey]; split_ifs with hw; exacts [h ⟨_, hw⟩, rfl]
  ⟨Quotient.lift (Sum.elim fx fc) fun a b e => (hk a).trans (e ▸ (hk b).symm), (fx.2.sumElim
    fc.2).quotient_lift _⟩
private def attInl {X C : Type} [TopologicalSpace X] [TopologicalSpace C]
    (r : C(C, ℝ)) (att : C({w : C | r w = 1}, X)) : C(X, AttSpace r att) :=
  ⟨fun x => Quotient.mk _ (.inl x), continuous_quot_mk.comp continuous_inl⟩
private def attInr {X C : Type} [TopologicalSpace X] [TopologicalSpace C]
    (r : C(C, ℝ)) (att : C({w : C | r w = 1}, X)) : C(C, AttSpace r att) :=
  ⟨fun w => Quotient.mk _ (.inr w), continuous_quot_mk.comp continuous_inr⟩
private lemma attGlue {X C : Type} [TopologicalSpace X] [TopologicalSpace C] (r : C(C, ℝ))
    (att : C({w : C | r w = 1}, X)) (w : {w : C | r w = 1}) :
    attInr r att w.1 = attInl r att (att w) := by
  classical exact sound (dif_pos w.2)
private lemma t2_attachSpace {X C : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace C] [CompactSpace C] [T2Space C] (r : C(C, ℝ))
    (att : C({w : C | r w = 1}, X)) : T2Space (AttSpace r att) :=
  t2_of_sep <| Quotient.ind₂ fun u v hne => by
    classical
    let qh : X ⊕ C → AttSpace r att := Quotient.mk (attachSetoid r att)
    have hmk (z) : qh (attachKey r att z) = qh z := sound <| by
      cases z; · rfl
      change attachKey r att _ = _; dsimp [attachKey]; split_ifs with h <;> simp [h]
    have hkn {z w} (hz : attachKey r att z = .inr w) : r w ≠ 1 := by
      cases z; · cases hz
      dsimp [attachKey] at hz; split_ifs at hz with h; exact (Sum.inr.inj hz) ▸ h
    change qh u ≠ qh v at hne; change ∃ f : C(AttSpace r att, ℝ), f (qh u) ≠ f (qh v)
    rw [← hmk u, ← hmk v] at hne ⊢
    let fr : C(AttSpace r att, ℝ) := attLift (.const _ 1) r Subtype.prop
    rcases hu : attachKey r att u with x₁ | w₁ <;> rcases hv : attachKey r att v with x₂ | w₂
    · obtain ⟨g, hg0, hg1, _⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x :=
        x₁)) (isClosed_singleton (x := x₂))
        (Set.disjoint_singleton.mpr fun e => hne (by rw [hu, hv, e]))
      obtain ⟨fc, hfc⟩ := ContinuousMap.exists_restrict_eq (isClosed_eq r.2 continuous_const)
        (g.comp att)
      exact ⟨attLift g fc fun w => congr_arg (· w) hfc,
        show g x₁ ≠ g x₂ by rw [hg0 rfl, hg1 rfl]; exact zero_ne_one⟩
    · exact ⟨fr, (hkn hv).symm⟩
    · exact ⟨fr, hkn hu⟩
    · obtain ⟨g, hg0, hg1, _⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x :=
        w₁)) (isClosed_singleton (x := w₂))
        (Set.disjoint_singleton.mpr fun e => hne (by rw [hu, hv, e]))
      exact ⟨attLift (.const _ 0) ⟨fun w => (1 - r w) * g w, by fun_prop⟩
        (fun w => by simp [show r w.1 = 1 from w.2]), fun e => hkn hv <| by
          have h0 : g w₁ = 0 := hg0 rfl; have h1 : g w₂ = 1 := hg1 rfl
          change (1 - r w₁) * g w₁ = (1 - r w₂) * g w₂ at e
          rw [h0, h1, mul_zero, mul_one] at e; exact (sub_eq_zero.mp e.symm).symm⟩
private def attHomeo {X C Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace C] [CompactSpace C] [T2Space C] [TopologicalSpace Y] [T2Space Y]
    {r : C(C, ℝ)} {att : C({w : C | r w = 1}, X)} (x₀ : X) (y₀ : Y)
    (eC : ColPt C {w | r w = 1} ≃ₜ Y) (he0 : eC (cBase C _) = y₀)
    (q : C(AttSpace r att, Y)) (hqX : ∀ x, q (attInl r att x) = y₀)
    (hqC : ∀ w, q (attInr r att w) = eC (cMap C _ w)) :
    ColPt (AttSpace r att) (Set.range (attInl r att)) ≃ₜ Y :=
  have : T2Space (AttSpace r att) := t2_attachSpace r att
  have hbd {w} (hw : q (attInr r att w) = y₀) : w ∈ {w | r w = 1} := cEq_iff.mp
    ((eC.injective ((hqC w).symm.trans (hw.trans he0.symm))).trans rfl)
  collapseHomeo (isCompact_range (attInl r att).2).isClosed q y₀ (ind <| Sum.rec (fun x
    => ⟨fun _ => ⟨x, rfl⟩, fun _ => hqX x⟩) fun w =>
      ⟨fun hw => ⟨_, (attGlue r att ⟨w, hbd hw⟩).symm⟩, fun ⟨_, hs⟩ => by
        classical
        by_cases h : r w = 1
        · exact (hqC w).trans ((congr_arg eC (cMap_in h)).trans he0)
        · have hk := Quotient.exact hs; change attachKey r att _ = attachKey r att _ at hk
          simp [attachKey, h] at hk⟩)
    (fun z _ => let ⟨u, hu⟩ := eC.surjective z; hu ▸ inductionOn u
      (Sum.rec (fun w => ⟨attInr r att w, hqC w⟩) fun _ => ⟨attInl r att x₀, (hqX x₀).trans
        he0.symm⟩))
    fun u₁ u₂ => inductionOn₂ u₁ u₂ fun c₁ c₂ h₁ he => by
      rcases c₁ with x | w₁; · exact (h₁ ⟨x, rfl⟩).elim
      rcases c₂ with x | w₂
      · exact (h₁ ⟨_, (attGlue r att ⟨w₁, hbd (he.trans (hqX x))⟩).symm⟩).elim
      rcases Quotient.exact (eC.injective ((hqC w₁).symm.trans (he.trans (hqC w₂))))
        with h | ⟨ha, _⟩
      exacts [by rw [Sum.inl.inj h], (h₁ ⟨_, (attGlue r att ⟨w₁, cEq_iff.mp
        (sound (.inr ⟨ha, .inr rfl⟩))⟩).symm⟩).elim]
private lemma exists_colHom {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] {B : Set X} (hB : IsClosed B) (H : C(X × I, Y)) (y₀ : Y)
    (hHb : ∀ x ∈ B, ∀ s, H (x, s) = y₀) : ∃ F : C(ColPt X B × I, Y),
    (∀ x s, F (cMap X B x, s) = H (x, s)) ∧ ∀ s, F (cBase X B, s) = y₀ := by
  have hct : T2Space (ColPt X B) := t2_collapsePt hB
  have : T2Space (Quotient (cSetoid X B) × I) := @Prod.t2Space _ _ _ hct _ inferInstance
  have : CompactSpace ((X ⊕ Unit) × I) :=
    @instCompactSpaceProd _ _ _ _ instCompactSpaceSum inferInstance
  have hqm : Continuous (Prod.map (Quotient.mk _ : X ⊕ Unit → ColPt X B) (@id I)) :=
    continuous_quot_mk.prodMap continuous_id
  exact ⟨⟨fun p => Quotient.liftOn p.1 (Sum.elim (H ⟨·, p.2⟩) fun _ => y₀) fun _ _ he => by
      rcases he with rfl | ⟨⟨_, h1, rfl⟩ | rfl, ⟨_, h2, rfl⟩ | rfl⟩
      exacts [rfl, (hHb _ h1 p.2).trans (hHb _ h2 p.2).symm, hHb _ h1 p.2, (hHb _ h2 p.2).symm,
        rfl], (hqm.isClosedMap.isQuotientMap hqm (Quotient.mk_surjective.prodMap (⟨·, rfl⟩))
     ).continuous_iff.mpr (((H.2.sumElim continuous_const).comp
       Homeomorph.sumProdDistrib.continuous).congr fun ⟨o, _⟩ => by cases o <;> rfl)⟩,
    fun _ _ => rfl, fun _ => rfl⟩
private def hRad (n : ℕ) : C(EDisk n × EDisk n, ℝ) :=
  ⟨fun w => max ‖w.1.1‖ ‖w.2.1‖, by fun_prop⟩
private abbrev HopfX {n : ℕ} (att : C(hBdry n, Sph n)) : Type := AttSpace (hRad n) att
private instance {n : ℕ} (att : C(hBdry n, Sph n)) : T2Space (HopfX att) :=
  have : CompactSpace (EDisk n × EDisk n) := instCompactSpaceProd
  t2_attachSpace (hRad n) att
private abbrev hLift {n : ℕ} {att : C(hBdry n, Sph n)} {Y : Type} [TopologicalSpace Y] :=
    @attLift _ _ Y _ _ _ (hRad n) att
private abbrev hInSph {n : ℕ} (att : C(hBdry n, Sph n)) := attInl (hRad n) att
private abbrev hInCell {n : ℕ} (att : C(hBdry n, Sph n)) := attInr (hRad n) att
private lemma hGlueEq {n : ℕ} (att : C(hBdry n, Sph n)) (w : hBdry n) : hInCell att w.1 =
    hInSph att (att w) := attGlue (hRad n) att w
private def hScale {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (w : EDisk n × EDisk n) : EDisk n × EDisk n :=
  let s := t / max 1 (t * hRad n w)
  have hs {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ hRad n w) : ‖s • v‖ ≤ 1 := by
    have hp : 0 < max 1 (t * hRad n w) := zero_lt_one.trans_le (le_max_left ..)
    rw [norm_smul, norm_of_nonneg (div_nonneg ht hp.le), div_mul_eq_mul_div]
    exact (div_le_one hp).mpr ((mul_le_mul_of_nonneg_left hv ht).trans (le_max_right ..))
  (⟨s • w.1.1, in_eDisk (hs (le_max_left ..))⟩, ⟨s • w.2.1, in_eDisk (hs (le_max_right ..))⟩)
private lemma hScale_mem {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {w : EDisk n × EDisk n} (h1 : 1 ≤ t *
    hRad n w) : hScale ht w ∈ hBdry n := by
  have hp : 0 < max 1 (t * hRad n w) := zero_lt_one.trans_le (le_max_left ..)
  have hf : 0 ≤ t / max 1 (t * hRad n w) := div_nonneg ht hp.le
  change max ‖_ • w.1.1‖ ‖_ • w.2.1‖ = 1
  rw [norm_smul, norm_smul, norm_of_nonneg hf, ← mul_max_of_nonneg _ _ hf, div_mul_eq_mul_div]
  exact (congr_arg (t * hRad n w / ·) (max_eq_right h1)).trans (div_self (zero_lt_one.trans_le
    h1).ne')
private lemma cont_hopfScale {n : ℕ} {t : Z → ℝ} (ht : Continuous t) (h0 : ∀ z, 0 ≤ t z) {w :
    Z → EDisk n × EDisk n} (hw : Continuous w) : Continuous fun z => hScale (h0 z) (w z) := by
  have hs : Continuous fun z => t z / max 1 (t z * hRad n (w z)) :=
    ht.div (continuous_const.max (ht.mul ((hRad n).2.comp hw))) fun _ =>
      (zero_lt_one.trans_le (le_max_left ..)).ne'
  exact ((hs.smul (by fun_prop)).subtype_mk _).prodMk ((hs.smul (by fun_prop)).subtype_mk _)
private lemma hopfX_ext_bott {m : ℕ} (hm : 1 ≤ m) (att : C(hBdry (2 * m), Sph (2 * m))) : ∃
    u ∈ KRed (HopfX att) (hInSph att (sBase (2 * m))),
      kMap (hInSph att) u = bGen m := by
  have hatt0 := hopfBdry_kMap_zero hm att
  obtain ⟨E₀, r₀, hE₀⟩ := kGroup_eq_kOf_sub_triv (bGen m)
  obtain ⟨k, hk⟩ := kOf_eq_iff.mp (sub_eq_zero.mp (by rwa [hE₀, map_sub] at hatt0))
  let E := E₀.dsum (.triv _ k); let r := r₀ + k
  obtain ⟨A, B, hAc, hBc, pA, pB, hBA, hAB⟩ := hk.trans (idemIso_triv_add _ r₀ k)
  let fc (p : hBdry (2 * m) × I) : ℂ := cos (pi / 2 * p.2.1)
  let fs (p : hBdry (2 * m) × I) : ℂ := sin (pi / 2 * p.2.1)
  let gP (p : hBdry (2 * m) × I) : SqMat (E.n + r) :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv <| Matrix.fromBlocks (fs p ^ 2 • E.P (att p.1))
      ((fs p * fc p) • B p.1) ((fs p * fc p) • A p.1) (fc p ^ 2 • 1)
  have hgPi (p) : gP p * gP p = gP p := by
    have hcs : fs p ^ 2 + fc p ^ 2 = 1 := by
      dsimp [fs, fc]; exact_mod_cast Real.sin_sq_add_cos_sq (pi / 2 * p.2.1)
    simp only [gP, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, E.idem (att p.1), show B p.1 * A p.1 = E.P (att
      p.1) from hBA p.1, show A p.1 * B p.1 = 1 from hAB p.1, idem_right_absorb (E.idem (att p.1))
      (pA p.1), idem_left_absorb (E.idem (att p.1)) (pB p.1), Matrix.mul_one, Matrix.one_mul, ←
      add_smul]
    congr 2 <;> [congr 1; congr 1; congr 1; congr 1] <;>
      [linear_combination fs p ^ 2 * hcs; linear_combination fs p * fc p * hcs;
       linear_combination fs p * fc p * hcs; linear_combination fc p ^ 2 * hcs]
  have : Continuous fc := by dsimp [fc]; fun_prop
  have : Continuous fs := by dsimp [fs]; fun_prop
  have hgPc : Continuous gP := continuous_matrix fun i j => by
    dsimp [gP]; cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
      dsimp <;> have := E.cont <;> fun_prop
  let fR (w : {w : EDisk (2 * m) × EDisk (2 * m) // 1 / 2 ≤ hRad (2 * m) w}) :=
    gP (⟨hScale two_pos.le w.1, hScale_mem two_pos.le (by linarith [w.2])⟩,
      ⟨2 * hRad _ w.1 - 1, by linarith [w.2],
        by linarith [show hRad _ w.1 ≤ 1 from max_le (eDisk_le w.1.1) (eDisk_le
          w.1.2)]⟩)
  let Pc : C(_, SqMat (E.n + r)) := ⟨_, cont_dite_le (hRad _).2 fR
    (hgPc.comp <| ((cont_hopfScale continuous_const _ continuous_subtype_val).subtype_mk _
      ).prodMk ((by fun_prop : Continuous fun w : {w // 1 / 2 ≤ hRad (2 * m) w} =>
        2 * hRad _ w.1 - 1).subtype_mk _)) (fun _ => mDsum 0 1) continuous_const
    fun w hw he => by
      have ht : 2 * hRad _ w - 1 = 0 := by linarith [show hRad _ w = 1 / 2 from he]
      have h0 : (⟨2 * hRad _ w - 1, by linarith [hw], by linarith⟩ : I) = 0 := Subtype.ext ht
      dsimp only [fR]; rw [h0]; simp [gP, fc, fs]; rfl⟩
  have hPc1 (b : hBdry (2 * m)) : Pc b.1 = gP (b, 1) := by
    have hb : hRad _ b.1 = 1 := b.2
    change (if h : 1 / 2 ≤ hRad _ b.1 then fR ⟨b.1, h⟩ else _) = _
    rw [dif_pos (by linarith)]
    have hs : (2 : ℝ) / max 1 (2 * hRad _ b.1) = 1 := by rw [hb]; norm_num
    exact congr_arg gP (Prod.ext (Subtype.ext (Prod.ext
      (Subtype.ext (by change ((2 : ℝ) / max 1 (2 * hRad _ b.1)) • b.1.1.1 = _; rw [hs,
        one_smul]))
      (Subtype.ext (by change ((2 : ℝ) / max 1 (2 * hRad _ b.1)) • b.1.2.1 = _; rw [hs,
        one_smul]))))
      (Subtype.ext (by change 2 * _ - 1 = 1; linarith)))
  have hPcr (w) : Pc w = mDsum 0 1 ∨ ∃ p, Pc w = gP p := by
    dsimp only [Pc, coe_mk]; split_ifs; exacts [.inr ⟨_, rfl⟩, .inl rfl]
  let FX := hLift ⟨fun s => mDsum (E.P s) (0 : SqMat r),
    cont_rectDsum E.cont continuous_const⟩ Pc fun b => (hPc1 b).trans <| by
      simp [gP, fc, fs, mRectSum, Set.Icc.coe_one]; rfl
  let BX : KBundle (HopfX att) := ⟨E.n + r, FX, FX.2, ind <| Sum.rec
    (fun s => by
      change mDsum (E.P s) (0 : SqMat r) * mDsum (E.P s) 0 = mDsum (E.P s) 0
      rw [matDsum_mul, E.idem s, mul_zero])
    fun w => (hPcr w).elim (fun h => by change Pc w * Pc w = Pc w; simp [h, matDsum_mul])
      fun ⟨p, h⟩ => by change Pc w * Pc w = Pc w; rw [h]; exact hgPi p⟩
  have hpull : kMap (hInSph att) (kOf BX - kOf (.triv _ r)) = bGen m := by
    let Z : KBundle (Sph (2 * m)) := ⟨r, 0, continuous_const, by simp⟩
    rw [map_sub, kMap_kOf, kMap_kOf, show BX.pullback (hInSph att) = E.dsum Z from rfl, kOf_dsum,
      kOf_zero_bundle (E := Z) fun _ => rfl, add_zero, kOf_dsum,
      show kOf (.triv (Sph (2 * m)) r) = kOf (.triv _ r₀) + kOf (.triv _ k) from
        (kOf_triv_add _ r₀ k).symm, hE₀]; abel
  exact ⟨_, (mem_kRed_iff _ _).mpr ((congr_arg (kRank _) hpull).trans ((mem_kRed_iff _ _).mp
    (bGen_mem m))), hpull⟩
private lemma attach_odd_zero {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {m : ℕ} (x₀ : X) (rD : C(EDisk (2 * m + 1), ℝ))
    (hrD : rD = ⟨fun d => ‖d.1‖, continuous_subtype_val.norm⟩)
    (aD : C({d | rD d = 1}, X)) (f : C(AttSpace rD aD, Sph (2 * (2 * m))))
    (qX : C(X, Sph (2 * (2 * m)))) (hfiX : ∀ x, f (attInl rD aD x) = qX x) {c : ℤ}
    (hc : c • kMap qX (bGen (2 * m)) = 0) : c • kMap f (bGen (2 * m)) = 0 := by
  subst hrD; let iX := attInl _ aD; have : T2Space (AttSpace _ aD) := t2_attachSpace _ aD
  let AX := Set.range iX; have hAX : IsClosed AX := (isCompact_range iX.2).isClosed
  have := isCompact_iff_compactSpace.mp hAX.isCompact
  obtain ⟨eXi, heXi⟩ : ∃ e : C(AX, X), ∀ a, iX (e a) = a.1 :=
    let eX : X ≃ₜ AX := (iX.2.subtype_mk _).homeoOfEquivCompactToT2
      (f := .ofBijective (fun x => ⟨iX x, x, rfl⟩)
        ⟨fun _ _ h => Sum.inl.inj (Quotient.exact (congr_arg Subtype.val h)),
         fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩)
    ⟨toCM eX.symm, fun a => congr_arg Subtype.val (eX.apply_symm_apply a)⟩
  obtain ⟨z, hz, he⟩ := (exact_col hAX (c • kMap f (bGen (2 * m)))).mp <| by
    rw [show inMap AX = iX.comp eXi from ext fun a => (heXi a).symm,
      ← kMap_comp, map_zsmul, map_zsmul, kMap_comp f, show f.comp iX = qX from ext hfiX,
      ← map_zsmul (kMap eXi), hc, map_zero]
  obtain ⟨eM, heMb⟩ : ∃ eM : ColPt _ AX ≃ₜ Sph (2 * m + 1), eM (cBase _ AX) = sBase _ :=
    ⟨attHomeo x₀ (sBase _) (dColHomeo (2 * m + 1)) rfl
      (attLift (att := aD) (.const _ (sBase _)) (diskCol _) fun d =>
        (diskCol_eq_base_iff d.1).mpr d.2) (fun _ => rfl) fun _ => rfl, rfl⟩
  rw [← he, (kMap_homeo_zero eM.symm).mp (kRed_odd m (kMap_kRed (toCM eM.symm)
    (eM.symm_apply_eq.mpr heMb.symm) hz)), map_zero]
private lemma hopf_scale_hom {m : ℕ}
    (ePC : ColPt (EDisk (2 * m) × EDisk (2 * m)) (hBdry (2 * m)) ≃ₜ Sph (2 * (2 * m)))
    (he0 : ePC (cBase _ _) = sBase _)
    (fg : C(ColPt (EDisk (2 * m) × EDisk (2 * m)) (hBdry (2 * m)), Sph (2 * (2 * m))))
    (hfg0 : fg (cBase _ _) = sBase _)
    (hfgm : ∀ w, fg (cMap _ _ w) = if 1 / 2 ≤ hRad _ w then sBase _
      else ePC (cMap _ _ (hScale two_pos.le w))) :
    kMap fg (bGen (2 * m)) = kMap (toCM ePC) (bGen (2 * m)) := by
  let B := hBdry (2 * m); let b₄ := sBase (2 * (2 * m))
  let hs (t : I) (w : EDisk (2 * m) × EDisk (2 * m)) :=
    hScale (t := 2 - t.1) (by linarith [t.2.2]) w
  have hsB w (hw : w ∈ B) (s : I) : hs s w ∈ B := hScale_mem (by linarith [s.2.2])
    (by have hw1 : hRad _ w = 1 := hw
        linarith [s.2.2, show (2 - s.1) * hRad _ w = 2 - s.1 by rw [hw1, mul_one]])
  let H0 : C((EDisk (2 * m) × EDisk (2 * m)) × I, Sph (2 * (2 * m))) :=
    ⟨fun p => ePC (cMap _ B (hs p.2 p.1)),
     ePC.2.comp ((cMap _ B).2.comp (cont_hopfScale (by fun_prop) _ continuous_fst))⟩
  obtain ⟨H, hHm, hHb⟩ := exists_colHom (isClosed_bdry (2 * m)) H0 b₄
    fun w hw s => (congr_arg ePC (cMap_in (hsB w hw s))).trans he0
  refine kMap_of_hom (f := fg) (g := toCM ePC) ⟨H,
    ind <| Sum.rec (fun w => ?_) fun _ => (hHb 0).trans hfg0.symm,
    ind <| Sum.rec (fun w => (hHm w 1).trans (congr_arg (fun u => ePC (cMap _ B u)) ?_))
      fun _ => (hHb 1).trans he0.symm⟩ _
  · have hc0 : (2 - (0 : I).1) / max 1 ((2 - (0 : I).1) * hRad _ w) =
        2 / max 1 (2 * hRad _ w) := by rw [show (2 - (0 : I).1 : ℝ) = 2 from sub_zero 2]
    refine (hHm w 0).trans ?_
    change ePC (cMap _ B (hs 0 w)) = fg (cMap _ B w)
    rw [hfgm, show hs 0 w = hScale two_pos.le w from
      Prod.ext (Subtype.ext (congr_arg (· • w.1.1) hc0))
        (Subtype.ext (congr_arg (· • w.2.1) hc0))]
    split_ifs with h
    · exact (congr_arg ePC (cMap_in (hScale_mem two_pos.le (by linarith)))).trans he0
    · rfl
  · have hc1 : (2 - (1 : I).1) / max 1 ((2 - (1 : I).1) * hRad _ w) = 1 := by
      rw [show (2 - (1 : I).1 : ℝ) = 1 by change (2 : ℝ) - 1 = 1; norm_num, one_mul,
        max_eq_left (show hRad (2 * m) w ≤ 1 from max_le (eDisk_le w.1) (eDisk_le w.2)), div_one]
    exact Prod.ext (Subtype.ext ((congr_arg (· • w.1.1) hc1).trans (one_smul ..)))
      (Subtype.ext ((congr_arg (· • w.2.1) hc1).trans (one_smul ..)))
private lemma hopfX_qX_inj {m : ℕ} (att : C(hBdry (2 * m), Sph (2 * m))) (ePC : ColPt (EDisk
    (2 * m) × EDisk (2 * m)) (hBdry (2 * m)) ≃ₜ Sph (2 * (2 * m))) (he0 : ePC (cBase _ _)
    = sBase _) (qX : C(HopfX att, Sph (2 * (2 * m)))) (hqS : ∀ s, qX (hInSph att s) = sBase
    _) (hqC : ∀ w, qX (hInCell att w) = ePC (cMap _ _ w)) {c : ℤ} (hc : c • kMap qX
    (bGen (2 * m)) = 0) : c = 0 := by
  let jS := hInSph att; let jC := hInCell att; let B := hBdry (2 * m)
  let rD : C(EDisk (2 * m + 1), ℝ) := ⟨fun d => ‖d.1‖, continuous_subtype_val.norm⟩
  let aD : C({d : EDisk (2 * m + 1) | rD d = 1}, HopfX att) := ⟨fun d =>
    jS ⟨d.1, mem_sphere_zero_iff_norm.mpr d.2⟩,
    jS.2.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
  let iX := attInl rD aD; let iD := attInr rD aD; let b₄ := sBase (2 * (2 * m))
  obtain ⟨f, hfiX, hfiD⟩ : ∃ f : C(AttSpace rD aD, Sph (2 * (2 * m))),
      (∀ x, f (iX x) = qX x) ∧ ∀ d, f (iD d) = b₄ :=
    ⟨attLift (att := aD) qX (.const _ b₄) fun _ => (hqS _).symm, fun _ => rfl, fun _ => rfl⟩
  have hMi : c • kMap f (bGen (2 * m)) = 0 :=
    attach_odd_zero (jS (sBase _)) rD rfl aD f qX hfiX hc
  have hsc2 : Continuous (hScale (n := 2 * m) two_pos.le) :=
    cont_hopfScale continuous_const _ continuous_id
  let Sh := {w : EDisk (2 * m) × EDisk (2 * m) // 1 / 2 ≤ hRad _ w}
  let gSh (w : Sh) : AttSpace rD aD := iD ⟨(2 - 2 * hRad _ w.1) •
    (att ⟨hScale two_pos.le w.1, hScale_mem two_pos.le (by linarith [w.2])⟩).1, in_eDisk (by
      have hr1 : hRad _ w.1 ≤ 1 := max_le (eDisk_le w.1.1) (eDisk_le w.1.2)
      have hr0 : (1 / 2 : ℝ) ≤ hRad _ w.1 := w.2
      rw [norm_smul, norm_of_nonneg (by linarith), norm_eq_of_mem_sphere]; linarith)⟩
  have hgSh : Continuous gSh := iD.2.comp <| ((by fun_prop : Continuous fun w : Sh =>
    2 - 2 * hRad _ w.1).smul (continuous_subtype_val.comp (att.2.comp ((hsc2.comp
      continuous_subtype_val).subtype_mk _)))).subtype_mk _
  let gR (w : EDisk (2 * m) × EDisk (2 * m)) :=
    if h : 1 / 2 ≤ hRad _ w then gSh ⟨w, h⟩ else iX (jC (hScale two_pos.le w))
  have hgRc : Continuous gR := cont_dite_le (hRad _).2 gSh hgSh _
    (iX.2.comp (jC.2.comp hsc2)) fun w h he => by
      have he' : hRad _ w = 1 / 2 := he
      have hB : hScale two_pos.le w ∈ B := hScale_mem two_pos.le (by linarith)
      have h1 : (2 - 2 * hRad _ w) • (att ⟨_, hB⟩).1 = (att ⟨_, hB⟩).1 := by rw [he']; norm_num
      exact (congr_arg iD (Subtype.ext h1)).trans ((attGlue rD aD ⟨⟨(att ⟨_, hB⟩).1, in_eDisk
        (norm_eq_of_mem_sphere _).le⟩, show ‖(att ⟨_, hB⟩).1‖ = 1 from norm_eq_of_mem_sphere
        _⟩).trans (congr_arg iX (hGlueEq att ⟨_, hB⟩).symm))
  obtain ⟨g, hgm, hgb⟩ : ∃ g : C(ColPt _ B, AttSpace rD aD),
      (∀ w, f (g (cMap _ B w)) = if 1 / 2 ≤ hRad _ w then b₄
        else qX (jC (hScale two_pos.le w))) ∧ g (cBase _ B) = iD ⟨0, in_eDisk (by simp)⟩ :=
    ⟨cLift (A := B) ⟨gR, hgRc⟩ (iD ⟨0, in_eDisk (by simp)⟩) fun w hw => by
      have hw1 : hRad _ w = 1 := hw; dsimp only [coe_mk, gR]
      rw [dif_pos (by linarith : (1 / 2 : ℝ) ≤ hRad _ w)]
      exact congr_arg iD (Subtype.ext (by simp [hw1])),
      fun w => by
        change f (gR w) = _; dsimp only [gR]; split_ifs with h; exacts [hfiD _, hfiX _], rfl⟩
  have hfg := hopf_scale_hom ePC he0 (f.comp g) ((congr_arg f hgb).trans (hfiD _)) fun w =>
    (hgm w).trans (by split_ifs; exacts [rfl, hqC _])
  exact zsmul_bottGen_zero <| (kMap_homeo_zero ePC).mp <| by
    rw [map_zsmul, ← hfg, ← kMap_comp, ← map_zsmul, hMi, map_zero]
private def oSusp {m : ℕ} (hm : 1 ≤ m) (h : C(Sph (2 * m - 1), Sph (2 * m - 1))) : C(Sph (2 * m),
    Sph (2 * m)) := (sCast (by omega)).comp ((uSusp h).comp (sCast (by omega)))
private lemma suspOdd_last {m : ℕ} (hm : 1 ≤ m) (h : C(Sph (2 * m - 1), Sph (2 * m - 1))) (z : Sph
    (2 * m)) : (oSusp hm h z).1 (.last (2 * m)) = z.1 (.last (2 * m)) :=
  (congr_arg (uSusp h _).1 (Fin.ext (by dsimp; omega) : _ = .last _)).trans
    ((freeSusp_last h _).trans (congr_arg z.1 (Fin.ext (by dsimp; omega))))
private def hemiMap (m : ℕ) (sgn : ℝ) (hsgn : sgn ^ 2 = 1) : C(EDisk (2 * m), Sph (2 * m)) :=
  ⟨fun u => sMk (Fin.lastCases (sgn * (1 - ‖u.1‖ ^ 2))
      fun i => sqrt (2 - ‖u.1‖ ^ 2) * u.1 i) (by
      have h1 : ‖u.1‖ ^ 2 ≤ 1 := by nlinarith [eDisk_le u, norm_nonneg u.1]
      rw [Fin.sum_univ_castSucc]; simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_pow,
        ← mul_sum, ← euc_sq, sq_sqrt (by linarith : 0 ≤ 2 - ‖u.1‖ ^ 2), hsgn]; ring),
   (cEucMk <| Fin.lastCases (by simp only [Fin.lastCases_last]; fun_prop)
      fun _ => by simp only [Fin.lastCases_castSucc]; fun_prop).subtype_mk _⟩
private lemma hemiMap_last (m : ℕ) (sgn : ℝ) (hsgn : sgn ^ 2 = 1) (u : EDisk (2 * m)) : (hemiMap m
    sgn hsgn u).1 (.last (2 * m)) = sgn * (1 - ‖u.1‖ ^ 2) := by
  exact @Fin.lastCases_last (2 * m) (fun _ => ℝ) (sgn * (1 - ‖u.1‖ ^ 2)) _
private lemma hemiMap_castSucc (m : ℕ) (sgn : ℝ) (hsgn : sgn ^ 2 = 1) (u : EDisk (2 * m)) (k : Fin
    (2 * m)) : (hemiMap m sgn hsgn u).1 k.castSucc = sqrt (2 - ‖u.1‖ ^ 2) * u.1 k :=
  @Fin.lastCases_castSucc (2 * m) (fun _ => ℝ) (sgn * (1 - ‖u.1‖ ^ 2)) _ k
private lemma hopfX_hemi {m : ℕ} (hm : 1 ≤ m) (att : C(hBdry (2 * m), Sph (2 * m))) {u :
    KGrp (HopfX att)} (hujS : kMap (hInSph att) u = bGen m) (sgn : ℝ) (hsgn : sgn ^ 2 = 1)
    (f : C(Sph (2 * m - 1), Sph (2 * m - 1))) (sl : C(EDisk (2 * m), HopfX att)) (hsl : sl =
    (hInSph att).comp ((oSusp hm f).comp (hemiMap m sgn hsgn))) (hfd : Odd (kDeg hm (oSusp hm
    f))) :
    let As : Set (HopfX att) := hInSph att '' {z | sgn * z.1 (.last (2 * m)) ≤ 0}
    ∃ (_ : IsClosed As) (α : KGrp (ColPt (HopfX att) As)) (q : C(Sph (2 * m), ColPt
      (HopfX att) As)) (c : ℤ), α ∈ KRed _ (cBase _ As) ∧ kMap (cMap _ As) α = u ∧ Odd
      c ∧ q (sBase (2 * m)) = cBase _ As ∧ (∀ d, q (diskCol (2 * m) d) =
      cMap _ As (sl d)) ∧
      kMap q α = c • bGen m := by
  let jS := hInSph att; let lst := Fin.last (2 * m)
  let tf (z : Sph (2 * m)) : ℝ := sgn * z.1 lst; have htf : Continuous tf := by fun_prop
  have htsq (z) : tf z ^ 2 = z.1 lst ^ 2 := by dsimp [tf]; rw [mul_pow, hsgn, one_mul]
  have hsc (z) : ∑ k : Fin (2 * m), z.1 k.castSucc ^ 2 = 1 - tf z ^ 2 := by
    have := sph_sq z; rw [Fin.sum_univ_castSucc, ← htsq z] at this; linarith
  have htle (z) : tf z ≤ 1 := by nlinarith [htsq z, sph_le1 z lst]
  have hH₀ : IsClosed {z | tf z ≤ 0} := isClosed_le htf continuous_const
  let As : Set (HopfX att) := jS '' {z | tf z ≤ 0}
  have hAs : IsClosed As := (hH₀.isCompact.image jS.2).isClosed
  have := isCompact_iff_compactSpace.mp hH₀.isCompact
  have := isCompact_iff_compactSpace.mp hAs.isCompact
  obtain ⟨α, hα, hαu⟩ := (exact_col hAs u).mp <| by
    let eH : {z | tf z ≤ 0} ≃ₜ As := ((jS.2.comp continuous_subtype_val).subtype_mk _
      ).homeoOfEquivCompactToT2 (f := .ofBijective (fun z => ⟨jS z.1, z.1, z.2, rfl⟩)
        ⟨fun _ _ e => Subtype.ext (Sum.inl.inj (Quotient.exact (congr_arg Subtype.val e))), fun ⟨_,
         z, hz, rfl⟩ => ⟨⟨z, hz⟩, rfl⟩⟩)
    rw [show inMap As = jS.comp ⟨fun a => (eH.symm a).1, by fun_prop⟩ from ext fun a
      => congr_arg Subtype.val (eH.apply_symm_apply a).symm, ← kMap_comp, hujS]
    refine kMap_eq_zero_of_avoid (by omega) _ (sMk (fun i => if i = lst then sgn else 0)
      (by simp [hsgn])) (fun a e => ?_) (bGen_mem m)
    have hle : sgn * (eH.symm a).1.1 lst ≤ 0 := (eH.symm a).2
    rw [show (eH.symm a).1 = _ from e] at hle; simp [← sq, hsgn] at hle; linarith
  let dc := dColHomeo (2 * m)
  let q : C(Sph (2 * m), ColPt _ As) := (cLift (A := dBdry (2 * m))
    ((cMap _ As).comp sl) (cBase _ As) fun d (hd : ‖d.1‖ = 1) => by
      rw [comp_apply, hsl]; refine cMap_in ⟨_, ?_, rfl⟩
      change sgn * (oSusp hm f _).1 lst ≤ 0; rw [suspOdd_last, hemiMap_last, hd]
      simp).comp (toCM dc.symm)
  have hqb : q (sBase _) = cBase _ As :=
    (congr_arg q (show sBase _ = dc (cBase _ _) from rfl)).trans <| by
      dsimp only [q, toCM, coe_comp, coe_mk, Function.comp_apply]
      rw [dc.symm_apply_apply]; rfl
  have hqd (d) : q (diskCol _ d) = cMap _ As (sl d) :=
    (congr_arg q (show diskCol _ d = dc (cMap _ _ d) from rfl)).trans <| by
      dsimp only [q, toCM, coe_comp, coe_mk, Function.comp_apply]
      rw [dc.symm_apply_apply]; rfl
  obtain ⟨c, hc⟩ := kRed_even_zsmul m (kMap_kRed q hqb hα)
  let dE (z : Sph (2 * m)) : EDisk (2 * m) :=
    ⟨eMk fun k => (sqrt (1 + max 0 (tf z)))⁻¹ * z.1 k.castSucc, in_eDisk <|
      (sq_le_one_iff₀ (norm_nonneg _)).mp ((euc_sq _).trans_le (by
        have h0 : 0 ≤ max 0 (tf z) := le_max_left ..
        simp only [mul_pow, ← mul_sum, hsc, inv_pow, sq_sqrt (by linarith :
          0 ≤ 1 + max 0 (tf z))]; rw [inv_mul_le_one₀ (by linarith)]
        by_cases h : 0 ≤ tf z
        · rw [max_eq_right h]; linarith [mul_nonneg (sub_nonneg.mpr (htle z)) h, sq_nonneg (tf z)]
        · rw [max_eq_left (le_of_not_ge h)]; linarith [sq_nonneg (tf z)]))⟩
  have hdn (z) (hz : 0 ≤ tf z) : ‖(dE z).1‖ ^ 2 = 1 - tf z := by
    have hp : 0 < 1 + tf z := by linarith [htle z]
    rw [euc_sq]; simp only [show ∀ k, (dE z).1 k = (sqrt (1 + max 0 (tf z)))⁻¹ *
      z.1 k.castSucc from fun _ => rfl, mul_pow, ← mul_sum, hsc, max_eq_right hz, inv_pow,
      sq_sqrt hp.le]; field_simp [hp.ne']; ring
  have hdE : Continuous dE := (cEucMk fun _ => ((Real.continuous_sqrt.comp (by fun_prop)
    ).inv₀ fun z => (sqrt_pos.mpr (by linarith [le_max_left (0 : ℝ) (tf z)])).ne').mul
    (by fun_prop)).subtype_mk _
  let qH : C(Sph (2 * m), Sph (2 * m)) := ⟨fun z => if tf z ≤ 0 then sBase _
    else diskCol _ (dE z), Continuous.if_le continuous_const ((diskCol _).2.comp
      hdE) htf continuous_const fun z hz => ((diskCol_eq_base_iff _).mpr
        ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa [hz] using hdn z hz.ge))).symm⟩
  have hqqH : q.comp qH = (cMap _ As).comp (jS.comp (oSusp hm f)) :=
    ext fun z => by
      change q (if tf z ≤ 0 then _ else _) = _; split_ifs with hz
      · exact hqb.trans (cMap_in (A := As)
          ⟨_, show sgn * _ ≤ 0 by rwa [suspOdd_last], rfl⟩).symm
      have hzp : 0 ≤ tf z := (not_le.mp hz).le; have hnv := hdn z hzp; rw [hqd, hsl]
      refine congr_arg (fun y => cMap _ As (jS (oSusp hm f y))) <| sExt <|
        Fin.lastCases (by rw [hemiMap_last, hnv]; dsimp only [tf]
                          linear_combination z.1 lst * hsgn) fun k => by
          rw [hemiMap_castSucc, hnv, show (dE z).1 k = (sqrt (1 + max 0 (tf z)))⁻¹ * z.1 k.castSucc
            from rfl]
          rw [max_eq_right hzp, show 2 - (1 - tf z) = 1 + tf z
            by ring, ← mul_assoc, mul_inv_cancel₀ (sqrt_pos.mpr (by linarith)).ne', one_mul]
  have h1 := congr_arg (kMap · α) hqqH
  rw [← kMap_comp, hc, map_zsmul, kDeg_spec hm, smul_smul, ← kMap_comp, hαu, ← kMap_comp, hujS,
    kDeg_spec hm] at h1
  have hcd : c * kDeg hm qH = kDeg hm (oSusp hm f) :=
    sub_eq_zero.mp (zsmul_bottGen_zero (by rw [sub_smul, h1, sub_self]))
  exact ⟨hAs, α, q, c, hα, hαu, (Int.odd_mul.mp (hcd.symm ▸ hfd)).1, hqb, hqd, hc⟩
private lemma hAtt_slice {m : ℕ} (hm : 1 ≤ m) (g : C(Sph (2 * m - 1) × Sph (2 * m - 1), Sph (2 *
    m - 1))) (u₀ : EDisk (2 * m)) (hu₀n : ‖u₀.1‖ = 1) (hu₀s : eVecToSph hm u₀.1 (hu₀n.symm ▸
    one_ne_zero) = sBase (2 * m - 1)) (pos : Bool) (d : EDisk (2 * m)) :
    let pr : hBdry (2 * m) := ⟨cond pos (d, u₀) (u₀, d), by
      cases pos <;> simp [hBdry, hu₀n, eDisk_le d]⟩
    hAtt hm g pr = oSusp hm
      (cond pos ⟨(g ⟨·, sBase _⟩), by fun_prop⟩ ⟨(g ⟨sBase _, ·⟩), by fun_prop⟩)
      (hemiMap m (cond pos 1 (-1)) (by cases pos <;> norm_num) d) := by
  intro pr; set sgn : ℝ := cond pos 1 (-1)
  have hsgn : sgn ^ 2 = 1 := by cases pos <;> simp [sgn]
  have ht : ‖pr.1.2.1‖ ^ 2 - ‖pr.1.1.1‖ ^ 2 = sgn * (1 - ‖d.1‖ ^ 2) := by
    cases pos <;> simp [pr, sgn, hu₀n]
  refine sExt <| Fin.lastCases ((dif_neg (lt_irrefl _)).trans <| ht.trans ((suspOdd_last hm _
    _).trans (hemiMap_last ..)).symm) fun i => ?_
  have hmeq : 2 * m = 2 * m - 1 + 1 := by omega
  refine (dif_pos i.2).trans (Eq.trans ?_ (freeSusp_castSucc _
    (sCast hmeq (hemiMap m sgn hsgn d)) ⟨i.1, by omega⟩).symm)
  have hyl : (sCast hmeq (hemiMap m sgn hsgn d)).1 (.last _) = sgn * (1 - ‖d.1‖ ^ 2) :=
    (congr_arg (hemiMap m sgn hsgn d).1 (Fin.ext (by dsimp; omega) : _ = .last (2 * m))).trans
      (hemiMap_last ..)
  rw [hyl, ← ht]; set r := sqrt (1 - (‖pr.1.2.1‖ ^ 2 - ‖pr.1.1.1‖ ^ 2) ^ 2)
  by_cases hd0 : ‖d.1‖ = 0
  · rw [dif_pos (by cases pos <;> simp [pr, hd0]),
      show r = 0 by cases pos <;> simp [r, pr, hu₀n, hd0], zero_mul]
  rw [dif_neg (by cases pos <;> simp [pr, hu₀n, hd0])]; by_cases hr : r = 0; · simp [hr]
  have hrd : r = sqrt (2 - ‖d.1‖ ^ 2) * ‖d.1‖ := by
    rw [show r = sqrt ((2 - ‖d.1‖ ^ 2) * ‖d.1‖ ^ 2) from congr_arg sqrt (by
      rw [ht, mul_pow, hsgn]; ring), Real.sqrt_mul
        (by linarith [pow_le_one₀ (n := 2) (norm_nonneg d.1) (eDisk_le d)]),
      sqrt_sq (norm_nonneg d.1)]
  refine congr_arg (r * ·) (congr_arg (fun y : Sph _ => y.1 ⟨i.1, by omega⟩) ?_)
  rw [show sSlice (sCast hmeq (hemiMap m sgn hsgn d)) = eVecToSph hm d.1 hd0
    from sExt fun l => by
      have hl2 : l.1 < 2 * m := by omega
      dsimp only [sSlice]; rw [dif_neg (by rwa [hyl, ← ht]), sphMk_apply, hyl, ← ht,
        show (sCast hmeq (hemiMap m sgn hsgn d)).1 l.castSucc = sqrt (2 - ‖d.1‖ ^ 2) *
          d.1 ⟨l.1, hl2⟩ from (congr_arg (hemiMap m sgn hsgn d).1 (show (⟨l.1, by omega⟩ :
            Fin (2 * m + 1)) = (⟨l.1, hl2⟩ : Fin (2 * m)).castSucc from Fin.ext rfl)).trans
            (hemiMap_castSucc m sgn hsgn d ⟨l.1, hl2⟩),
        show sqrt (1 - (‖pr.1.2.1‖ ^ 2 - ‖pr.1.1.1‖ ^ 2) ^ 2) = r from rfl, hrd]
      change _ = ‖d.1‖⁻¹ * d.1 ⟨l.1, hl2⟩; field_simp [hd0, left_ne_zero_of_mul (hrd ▸ hr)]]
  cases pos <;> dsimp [pr, cond] <;> rw [hu₀s]
private lemma hopfX_kernel {m : ℕ} (att : C(hBdry (2 * m), Sph (2 * m)))
    (qX : C(HopfX att, Sph (2 * (2 * m))))
    (eXA : ColPt (HopfX att) (Set.range (hInSph att)) ≃ₜ Sph (2 * (2 * m)))
    (heXAm : ∀ x, eXA (cMap _ _ x) = qX x) (heXAb : eXA (cBase _ _) = sBase _)
    (y : KGrp (HopfX att)) (hy : kMap (hInSph att) y = 0) :
    ∃ c : ℤ, y = c • kMap qX (bGen (2 * m)) := by
  let jS := hInSph att; let A := Set.range jS
  have := isCompact_iff_compactSpace.mp (isCompact_range jS.2)
  obtain ⟨eSi, heSi⟩ : ∃ e : C(A, Sph (2 * m)), ∀ a, jS (e a) = a.1 :=
    let eS : Sph (2 * m) ≃ₜ A := (jS.2.subtype_mk _).homeoOfEquivCompactToT2
      (f := .ofBijective (fun z => ⟨jS z, z, rfl⟩)
        ⟨fun _ _ e => Sum.inl.inj (Quotient.exact (congr_arg Subtype.val e)),
         fun ⟨_, z, h⟩ => ⟨z, Subtype.ext h⟩⟩)
    ⟨toCM eS.symm, fun a => congr_arg Subtype.val (eS.apply_symm_apply a)⟩
  obtain ⟨w, hw, rfl⟩ := (exact_col (isCompact_range jS.2).isClosed y).mp <| by
    change kMap (inMap A) y = 0
    rw [show inMap A = jS.comp eSi from ext fun a => (heSi a).symm, ← kMap_comp, hy, map_zero]
  obtain ⟨c, hc⟩ := kRed_even_zsmul (2 * m)
    (kMap_kRed (toCM eXA.symm) (eXA.symm_apply_eq.mpr heXAb.symm) hw)
  refine ⟨c, ?_⟩
  rw [show qX = (toCM eXA).comp (cMap _ A) from ext fun x => (heXAm x).symm,
    ← kMap_comp, ← map_zsmul]
  exact congr_arg _ <| sub_eq_zero.mp <| (kMap_homeo_zero eXA.symm).mp <| by
    rw [map_sub, hc, map_zsmul, kMap_comp, show (toCM eXA).comp (toCM eXA.symm) = .id _ from
      ext eXA.apply_symm_apply, kMap_id, sub_self]
private lemma hopfX_q12_pull {m : ℕ} {P₁ P₂ : Type} [TopologicalSpace P₁] [CompactSpace P₁]
    [T2Space P₁] [TopologicalSpace P₂] [CompactSpace P₂] [T2Space P₂] {p₁ : P₁} {p₂ : P₂}
    {α₁ : KGrp P₁} {α₂ : KGrp P₂} (q₁ : C(Sph (2 * m), P₁)) (q₂ : C(Sph (2 * m), P₂))
    (hq₁b : q₁ (sBase _) = p₁) (hq₂b : q₂ (sBase _) = p₂) {c₁ c₂ : ℤ}
    (hq₁k : kMap q₁ α₁ = c₁ • bGen m) (hq₂k : kMap q₂ α₂ = c₂ • bGen m)
    (w : KGrp (Smash P₁ P₂ p₁ p₂)) (hw : w ∈ KRed _ (smBase p₁ p₂))
    (hws : kMap (smMap p₁ p₂) w = kMap pFst α₁ * kMap pSnd α₂) :
    ∃ F : C(Smash (Sph (2 * m)) (Sph (2 * m)) (sBase _) (sBase _), Smash P₁ P₂ p₁ p₂),
      (∀ a b, F (smMap _ _ (a, b)) = smMap p₁ p₂ (q₁ a, q₂ b)) ∧
      F (smBase _ _) = smBase p₁ p₂ ∧ kMap F w = (c₁ * c₂) •
        kMap ((sCast (by omega : 2 * m + 2 * m = 2 * (2 * m))).comp (toCM (sphSm _ _)))
          (bGen (2 * m)) :=
  ⟨smMap2 q₁ q₂ hq₁b hq₂b, fun _ _ => rfl, rfl, by
    have h4 : 2 * m + 2 * m = 2 * (2 * m) := by omega
    let scSm : C(_, Sph (2 * (2 * m))) := (sCast h4).comp (toCM (sphSm (2 * m) (2 * m)))
    refine sub_eq_zero.mp <| kMap_smMap_inj (sBase (2 * m)) (sBase (2 * m))
      (sub_mem (kMap_kRed _ rfl hw) (zsmul_mem (kMap_kRed scSm
        ((congr_arg (sCast h4) (sphSmash_base _ _)).trans (sCast_base h4)) (bGen_mem _)) _)) ?_
    have hbp : kMap (scSm.comp (smMap _ _)) (bGen (2 * m)) =
        kMap pFst (bGen m) * kMap pSnd (bGen m) :=
      (show ∀ r (e : m + m = r), kMap ((sCast (by omega : 2 * m + 2 * m = 2 * r)).comp
        ((toCM (sphSm _ _)).comp (smMap _ _))) (bGen r) = _ by
          rintro _ rfl; exact bottGen_add_pull m m) (2 * m) (two_mul m).symm
    rw [map_sub, map_zsmul, kMap_comp, show (smMap2 q₁ q₂ hq₁b hq₂b).comp (smMap _ _) =
      (smMap p₁ p₂).comp (q₁.prodMap q₂) from rfl, ← kMap_comp, hws, map_mul, kMap_comp,
      kMap_comp, show pFst.comp (q₁.prodMap q₂) = q₁.comp pFst from rfl,
      show pSnd.comp (q₁.prodMap q₂) = q₂.comp pSnd from rfl, ← kMap_comp, ← kMap_comp,
      hq₁k, hq₂k, map_zsmul, map_zsmul, kMap_comp, hbp, smul_mul_smul_comm, sub_self]⟩
private lemma hopfX_diag_hom {m : ℕ} (att : C(hBdry (2 * m), Sph (2 * m)))
    (u₀ : EDisk (2 * m)) (hu₀n : ‖u₀.1‖ = 1)
    (hatt : ∀ b : hBdry (2 * m), (att b).1 (.last _) = ‖b.1.2.1‖ ^ 2 - ‖b.1.1.1‖ ^ 2)
    (hAnc : IsClosed (hInSph att '' {z | (1 : ℝ) * z.1 (.last _) ≤ 0}))
    (hApc : IsClosed (hInSph att '' {z | (-1 : ℝ) * z.1 (.last _) ≤ 0})) :
    let An := hInSph att '' {z | (1 : ℝ) * z.1 (.last _) ≤ 0}
    let Ap := hInSph att '' {z | (-1 : ℝ) * z.1 (.last _) ≤ 0}
    let smAA := smMap (cBase _ An) (cBase _ Ap)
    ∃ H : C(ColPt (EDisk (2 * m) × EDisk (2 * m)) (hBdry (2 * m)) × I,
        Smash (ColPt _ An) (ColPt _ Ap) (cBase _ An) (cBase _ Ap)),
      (∀ d₁ d₂, H (cMap _ _ (d₁, d₂), 0) =
        smAA (cMap _ An (hInCell att (d₁, d₂)), cMap _ Ap (hInCell att (d₁, d₂)))) ∧
      (∀ d₁ d₂, H (cMap _ _ (d₁, d₂), 1) =
        smAA (cMap _ An (hInCell att (d₁, u₀)), cMap _ Ap (hInCell att (u₀, d₂)))) ∧
      ∀ s, H (cBase _ _, s) = smBase _ _ := by
  let jS := hInSph att; let jC := hInCell att
  let An := jS '' {z | (1 : ℝ) * z.1 (.last _) ≤ 0}
  let Ap := jS '' {z | (-1 : ℝ) * z.1 (.last _) ≤ 0}
  have := t2_collapsePt hAnc; have := t2_collapsePt hApc
  let smAA := smMap (cBase _ An) (cBase _ Ap)
  let segD (p : EDisk (2 * m) × I) : EDisk (2 * m) :=
    ⟨(1 - p.2.1) • p.1.1 + p.2.1 • u₀.1, in_eDisk <| (norm_add_le ..).trans <| by
      rw [norm_smul, norm_smul, norm_of_nonneg (sub_nonneg.mpr p.2.2.2), norm_of_nonneg p.2.2.1,
        hu₀n, mul_one]; nlinarith [eDisk_le p.1, p.2.2.1, p.2.2.2]⟩
  have hsegC : Continuous segD := (by fun_prop : Continuous fun p : EDisk (2 * m) × I =>
    (1 - p.2.1) • p.1.1 + p.2.1 • u₀.1).subtype_mk _
  let Hraw : C((EDisk (2 * m) × EDisk (2 * m)) × I, _) :=
    ⟨fun q => smAA (cMap _ An (jC (q.1.1, segD (q.1.2, q.2))),
        cMap _ Ap (jC (segD (q.1.1, q.2), q.1.2))),
     smAA.2.comp (((cMap _ An).2.comp (jC.2.comp ((continuous_fst.comp continuous_fst).prodMk
       (hsegC.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))).prodMk
       ((cMap _ Ap).2.comp (jC.2.comp ((hsegC.comp ((continuous_fst.comp continuous_fst).prodMk
         continuous_snd)).prodMk (continuous_snd.comp continuous_fst)))))⟩
  obtain ⟨H, hHm, hHb⟩ :=
    exists_colHom (isClosed_bdry (2 * m)) Hraw (smBase _ _) fun ⟨d₁, d₂⟩ h s =>
    ((max_choice ‖d₁.1‖ ‖d₂.1‖).imp (·.symm.trans h) (·.symm.trans h)).elim
      (fun h1 => by
        have hmB : (d₁, segD (d₂, s)) ∈ hBdry (2 * m) :=
          (max_eq_left ((eDisk_le _).trans h1.symm.le)).trans h1
        exact smMap_mem (.inl ((congr_arg (cMap _ An) (hGlueEq att ⟨_, hmB⟩)).trans <|
          cMap_in ⟨_, show (1 : ℝ) * (att ⟨_, hmB⟩).1 _ ≤ 0 by
            rw [hatt, h1]; nlinarith [eDisk_le (segD (d₂, s)),
              norm_nonneg (segD (d₂, s)).1], rfl⟩)))
      fun h2 => by
        have hmB : (segD (d₁, s), d₂) ∈ hBdry (2 * m) :=
          (max_eq_right ((eDisk_le _).trans h2.symm.le)).trans h2
        exact smMap_mem (.inr ((congr_arg (cMap _ Ap) (hGlueEq att ⟨_, hmB⟩)).trans <|
          cMap_in ⟨_, show (-1 : ℝ) * (att ⟨_, hmB⟩).1 _ ≤ 0 by
            rw [hatt, h2]; nlinarith [eDisk_le (segD (d₁, s)),
              norm_nonneg (segD (d₁, s)).1], rfl⟩))
  have hs0 d : segD (d, 0) = d := Subtype.ext (by simp [segD])
  have hs1 d : segD (d, 1) = u₀ := Subtype.ext (by simp [segD])
  exact ⟨H, fun d₁ d₂ => (hHm _ 0).trans (by dsimp only [Hraw, coe_mk]; rw [hs0, hs0]),
    fun d₁ d₂ => (hHm _ 1).trans (by dsimp only [Hraw, coe_mk]; rw [hs1, hs1]), hHb⟩
private lemma adams_endgame {X : Type} [TopologicalSpace X] [CompactSpace X] {m : ℕ} (hm : 1 ≤ m)
    (jS : C(Sph (2 * m), X)) (qX : C(X, Sph (2 * (2 * m)))) (u : KGrp X)
    (hujS : kMap jS u = bGen m)
    (hker : ∀ y, kMap jS y = 0 → ∃ c : ℤ, y = c • kMap qX (bGen (2 * m)))
    (hv_nz : ∀ c : ℤ, c • kMap qX (bGen (2 * m)) = 0 → c = 0)
    {h : ℤ} (hh : Odd h) (hu2 : u * u = h • kMap qX (bGen (2 * m))) : m = 1 ∨ m = 2 ∨ m = 4 := by
  let v := kMap qX (bGen (2 * m))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have heig (a : ℕ) [Fact a.Prime] : ∃ μ : ℤ, psiP a u = (a : ℤ) ^ m • u + μ • v :=
    (hker (psiP a u - (a : ℤ) ^ m • u) (by
      rw [map_sub, map_zsmul, ← psiP_nat, hujS, psiP_bGen, sub_self])).imp
      fun _ => eq_add_of_sub_eq'
  obtain ⟨μ₂, h2u⟩ := heig 2; obtain ⟨μ₃, h3u⟩ := heig 3
  have h2m : (2 : ℤ) ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
  obtain ⟨w, hw⟩ := psi2_sub_sq u; have h2 := congr_arg (kMap jS) hw
  rw [map_sub, show psi2 u = psiP 2 u from rfl, ← psiP_nat, map_mul, hujS, psiP_bGen,
    bGen_sq hm, sub_zero, map_nsmul, ← natCast_zsmul] at h2
  change (2 : ℤ) ^ m • bGen m = (2 : ℤ) • kMap jS w at h2; rw [h2m, mul_smul] at h2
  obtain ⟨d, hd⟩ := kRed_even_zsmul m <| (mem_kRed_iff _ _).mpr <| by
    have h0 := congr_arg (kRank (sBase _)) h2
    simp only [map_zsmul, (mem_kRed_iff _ _).mp (bGen_mem m), smul_eq_mul, mul_zero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (by norm_num)
  obtain rfl : d = 2 ^ (m - 1) := by
    linarith [zsmul_bottGen_zero (d := 2 * (2 ^ (m - 1) - d))
      (by rw [mul_sub, sub_smul, mul_smul, h2, mul_smul, ← hd, sub_self])]
  obtain ⟨c, hc⟩ := hker (w - (2 : ℤ) ^ (m - 1) • u)
    (by rw [map_sub, hd, map_zsmul, hujS, sub_self])
  have hμ₂ : Odd μ₂ := by
    rw [show psi2 u = psiP 2 u from rfl, h2u, hu2, eq_add_of_sub_eq' hc, smul_add,
      show (2 : ℕ) • (2 : ℤ) ^ (m - 1) • u = ((2 : ℕ) : ℤ) ^ m • u by
        rw [← natCast_zsmul, ← mul_smul]; exact congr_arg (· • u) h2m.symm] at hw
    obtain rfl : h + 2 * c = μ₂ := by
      symm; linarith [hv_nz (μ₂ - h - 2 * c) (by
        rw [sub_smul, sub_smul, mul_smul]; dsimp [v] at hw ⊢
        rw [← natCast_zsmul (a := c • _) 2] at hw; push_cast at hw; linear_combination hw)]
    exact hh.add_even ⟨c, by ring⟩
  have hex (a b : ℕ) [Fact a.Prime] [Fact b.Prime] {μa μb : ℤ}
      (ha : psiP a u = (a : ℤ) ^ m • u + μa • v) (hb : psiP b u = (b : ℤ) ^ m • u + μb • v) :
      psiP a (psiP b u) = ((b : ℤ) ^ m * (a : ℤ) ^ m) • u +
        ((b : ℤ) ^ m * μa + μb * (a : ℤ) ^ (2 * m)) • v := by
    rw [hb, map_add, map_zsmul, map_zsmul, ha, show psiP a v = (a : ℤ) ^ (2 * m) • v by
      dsimp only [v]; rw [psiP_nat, psiP_bGen, map_zsmul], smul_add]
    simp only [smul_smul, add_assoc, ← add_smul]
  have hc23 : psiP 2 (psiP 3 u) = psiP 3 (psiP 2 u) := psi23_comm u
  rw [hex 2 3 h2u h3u, hex 3 2 h3u h2u, show ((2 : ℕ) : ℤ) ^ m * ((3 : ℕ) : ℤ) ^ m = ((3 : ℕ) : ℤ) ^
    m * ((2 : ℕ) : ℤ) ^ m from mul_comm ..] at hc23
  have heq := hv_nz _ (by rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel hc23))
  rw [mul_comm 2 m, pow_mul, pow_mul] at heq
  exact two_pow_dvd_sub hm <|
    (((show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow (m := m) (n := m)).mul_right
      ((let ⟨k, hk⟩ := hμ₂; ⟨-k, 1, by rw [hk]; ring⟩ : IsCoprime (2 : ℤ) μ₂).pow_left)
      ).dvd_of_dvd_mul_left ⟨((2 : ℤ) ^ m - 1) * μ₃, by
        simp only [Nat.cast_ofNat] at heq; linear_combination -heq⟩
private lemma odd_bideg {m : ℕ} (hm : 1 ≤ m) (g : C(Sph (2 * m - 1) × Sph (2 * m - 1), Sph (2
    * m - 1))) (hd₁ : Odd (kDeg hm (oSusp hm ⟨(g ⟨·, sBase (2 * m - 1)⟩), by fun_prop⟩))) (hd₂ :
    Odd (kDeg hm (oSusp hm ⟨(g ⟨sBase (2 * m - 1), ·⟩), by fun_prop⟩))) : m = 1 ∨ m = 2 ∨ m = 4
    := by
  let p₀ := sBase (2 * m - 1)
  let f₁ : C(Sph (2 * m - 1), Sph (2 * m - 1)) := ⟨(g ⟨·, p₀⟩), by fun_prop⟩
  let f₂ : C(Sph (2 * m - 1), Sph (2 * m - 1)) := ⟨(g ⟨p₀, ·⟩), by fun_prop⟩
  have hu₀n : ‖eMk fun i : Fin (2 * m) => p₀.1 ⟨i.1, by omega⟩‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| (euc_sq _).trans <|
      (((finCongr (by omega)).sum_comp (p₀.1 · ^ 2)).trans (sph_sq p₀)).trans (one_pow 2).symm
  let u₀ : EDisk (2 * m) := ⟨_, in_eDisk hu₀n.le⟩
  have hu₀s : eVecToSph hm u₀.1 (by simp [u₀, hu₀n]) = p₀ :=
    sExt fun _ => by simp [eVecToSph, u₀, hu₀n]
  obtain ⟨att, hatte⟩ : ∃ a, a = hAtt hm g := ⟨_, rfl⟩
  let jS := hInSph att; let jC := hInCell att
  let A := Set.range jS; let B := hBdry (2 * m)
  obtain ⟨u, _, hujS⟩ := hopfX_ext_bott hm att
  obtain ⟨hPC, hPCb, hPCm⟩ : ∃ h : ColPt _ B ≃ₜ Sph (2 * m + 2 * m), h (cBase _ B) =
      sBase _ ∧ ∀ w, h (cMap _ B w) = sphSm (2 * m) (2 * m) (smMap _ _
      (diskCol _ w.1, diskCol _ w.2)) := ⟨hopfProdHomeo (2 * m), rfl, fun _
      => rfl⟩
  obtain ⟨ePC, hePCm, hePCb⟩ : ∃ ePC : ColPt _ B ≃ₜ Sph (2 * (2 * m)),
      (∀ w, ePC (cMap _ B w) = sCast (by omega) (hPC (cMap _ B w))) ∧
      ePC (cBase _ B) = sBase _ := ⟨hPC.trans (sCastEqv (by omega)), fun _ => rfl,
      (congr_arg _ hPCb).trans (sCast_base (by omega : 2 * m + 2 * m = 2 * (2 * m)))⟩
  obtain ⟨qX, hqXS, hqXC⟩ : ∃ qX : C(HopfX att, Sph (2 * (2 * m))),
      (∀ s, qX (jS s) = sBase _) ∧ ∀ w, qX (jC w) = ePC (cMap _ B w) :=
    ⟨hLift (.const _ (sBase _)) ((toCM ePC).comp (cMap _ B)) fun b =>
      (congr_arg ePC (cMap_in b.2)).trans hePCb, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨eXA, heXAm, heXAb⟩ : ∃ e : ColPt _ A ≃ₜ Sph (2 * (2 * m)),
      (∀ x, e (cMap _ A x) = qX x) ∧ e (cBase _ A) = sBase _ :=
    ⟨attHomeo (sBase _) (sBase _) ePC hePCb qX hqXS hqXC,
      fun _ => rfl, rfl⟩
  have hv_nz (c : ℤ) (hc : c • kMap qX (bGen (2 * m)) = 0) : c = 0 :=
    hopfX_qX_inj att ePC hePCb qX hqXS hqXC hc
  have hker := hopfX_kernel att qX eXA heXAm heXAb
  let sl (pos : Bool) : C(EDisk (2 * m), HopfX att) :=
    jC.comp ⟨fun d => cond pos (d, u₀) (u₀, d), by cases pos <;> dsimp [cond] <;> fun_prop⟩
  have hsl (pos : Bool) : sl pos = jS.comp ((oSusp hm (cond pos f₁ f₂)).comp
      (hemiMap m (cond pos 1 (-1)) (by cases pos <;> norm_num))) := ext fun d =>
      have hbp : cond pos (d, u₀) (u₀, d) ∈ hBdry (2 * m) := by
        cases pos
        exacts [(max_eq_left ((eDisk_le d).trans hu₀n.symm.le)).trans hu₀n, (max_eq_right
          ((eDisk_le d).trans hu₀n.symm.le)).trans hu₀n]
      (hGlueEq att ⟨_, hbp⟩).trans <|
        congr_arg jS (by subst hatte; cases pos <;> exact hAtt_slice hm g u₀ hu₀n hu₀s _ d)
  obtain ⟨hAnc, α₁, q₁, c₁, hα₁, hα₁u, hc₁, hq₁b, hq₁d, hq₁k⟩ :=
    hopfX_hemi hm att hujS 1 (by norm_num) f₁ (sl true) (hsl true) hd₁
  obtain ⟨hApc, α₂, q₂, c₂, hα₂, hα₂u, hc₂, hq₂b, hq₂d, hq₂k⟩ :=
    hopfX_hemi hm att hujS (-1) (by norm_num) f₂ (sl false) (hsl false) hd₂
  let An : Set (HopfX att) := jS '' {z | (1 : ℝ) * z.1 (.last _) ≤ 0}
  let Ap : Set (HopfX att) := jS '' {z | (-1 : ℝ) * z.1 (.last _) ≤ 0}
  have := t2_collapsePt hAnc; have := t2_collapsePt hApc
  obtain ⟨w, hw, hws⟩ := ex_smash_prod hα₁ hα₂
  let smAA := smMap (cBase (HopfX att) An) (cBase (HopfX att) Ap)
  obtain ⟨Δ, hΔm, hΔb⟩ : ∃ Δ : C(ColPt (HopfX att) A, _), (∀ x, Δ (cMap (HopfX att) A x) = smAA
      (cMap (HopfX att) An x, cMap (HopfX att) Ap x)) ∧ Δ (cBase (HopfX att) A) = smBase _ _ :=
    ⟨cLift (A := A) (smAA.comp ((cMap (HopfX att) An).prodMk (cMap (HopfX att) Ap))) (smBase _ _)
      (by rintro _ ⟨z, rfl⟩; exact (le_total (z.1 (.last _)) 0).elim
            (fun hz => smMap_mem (.inl (cMap_in ⟨z, show (1 : ℝ) * z.1 _ ≤ 0 by linarith, rfl⟩)))
            fun hz => smMap_mem (.inr (cMap_in ⟨z, show (-1 : ℝ) * z.1 _ ≤ 0 by linarith, rfl⟩))),
      fun _ => rfl, rfl⟩
  have husq : u * u = kMap (Δ.comp (cMap (HopfX att) A)) w := by
    let d12 := (cMap (HopfX att) An).prodMk (cMap (HopfX att) Ap)
    refine ((congr_arg₂ (· * ·) hα₁u.symm hα₂u.symm).trans ?_).trans
      (congr_arg (kMap · w) (ext hΔm : _ = smAA.comp d12).symm)
    exact ((congr_arg₂ (· * ·) (kMap_comp pFst d12 α₁).symm (kMap_comp pSnd d12 α₂).symm).trans
      (((map_mul (kMap d12) ..).symm.trans (congr_arg (kMap d12) hws.symm)).trans
        (kMap_comp smAA d12 w)))
  obtain ⟨Hbar, hHbm0, hHbm1, hHbb⟩ :=
    hopfX_diag_hom att u₀ hu₀n (fun _ => hatte ▸ dif_neg (lt_irrefl _)) hAnc hApc
  obtain ⟨q12, hq12m, hq12b, hq12⟩ := hopfX_q12_pull q₁ q₂ hq₁b hq₂b hq₁k hq₂k w hw hws
  obtain ⟨eSm, heSmm, heSmb⟩ : ∃ e : _ ≃ₜ Sph (2 * m + 2 * m),
      (∀ p, e (smMap _ _ p) = sphSm (2 * m) (2 * m) (smMap _ _ p)) ∧
      e (smBase _ _) = sBase _ := ⟨sphSm (2 * m) (2 * m), fun _ => rfl, rfl⟩
  let g0 := Δ.comp ((toCM eXA.symm).comp (toCM ePC))
  let g1 := q12.comp ((toCM eSm.symm).comp (toCM hPC))
  have hΔ : kMap g0 w = kMap g1 w := kMap_hom (f := g0) (g := g1) Hbar
    (ind <| Sum.rec (fun ⟨d₁, d₂⟩ => (hHbm0 d₁ d₂).trans <| (hΔm _).symm.trans
        (congr_arg Δ (eXA.eq_symm_apply.mpr ((heXAm _).trans (hqXC _)))))
      fun _ => (hHbb 0).trans <| hΔb.symm.trans
        (congr_arg Δ (eXA.eq_symm_apply.mpr (heXAb.trans hePCb.symm))))
    (ind <| Sum.rec (fun ⟨d₁, d₂⟩ => (hHbm1 d₁ d₂).trans <| by
        refine ((congr_arg₂ (fun a b => smAA (a, b)) (hq₁d d₁).symm (hq₂d d₂).symm).trans
          (hq12m _ _).symm).trans (congr_arg q12 (eSm.eq_symm_apply.mpr ?_))
        exact (heSmm _).trans (hPCm (d₁, d₂)).symm)
      fun _ => (hHbb 1).trans <| hq12b.symm.trans
        (congr_arg q12 (eSm.eq_symm_apply.mpr (heSmb.trans hPCb.symm)))) w
  let pX := (toCM ePC.symm).comp qX
  have h0p : Δ.comp (cMap (HopfX att) A) = g0.comp pX := ext fun x => congr_arg Δ
    ((eXA.eq_symm_apply.mpr (heXAm x)).trans (congr_arg eXA.symm (ePC.apply_symm_apply _).symm))
  have hL : kMap (Δ.comp (cMap (HopfX att) A)) w = kMap (g1.comp pX) w :=
    (congr_arg (kMap · w) h0p).trans (((kMap_comp g0 pX w).symm.trans
      (congr_arg (kMap pX) hΔ)).trans (kMap_comp g1 pX w))
  have hu2 : u * u = (c₁ * c₂) • kMap qX (bGen (2 * m)) := by
    refine (husq.trans hL).trans ?_
    let rX := ((toCM eSm.symm).comp (toCM hPC)).comp pX
    refine ((kMap_comp q12 rX w).symm.trans ((congr_arg (kMap rX) hq12).trans
      ((map_zsmul (kMap rX) ..).trans (congr_arg (_ • ·) (kMap_comp _ rX _))))).trans ?_
    refine congr_arg (_ • kMap · _) <| ext fun x => ?_
    have heS (z) : sphSm (2 * m) (2 * m) z = eSm z :=
      inductionOn z (Sum.rec (fun p => (heSmm p).symm) fun _ =>
        (sphSmash_base _ _).trans heSmb.symm)
    have hmm : 2 * m + 2 * m = 2 * (2 * m) := (two_mul (2 * m)).symm
    change sCast hmm (sphSm (2 * m) (2 * m) (eSm.symm (hPC (ePC.symm (qX x))))) = qX x
    rw [heS, eSm.apply_symm_apply]; obtain ⟨z, hz⟩ := ePC.surjective (qX x)
    rw [← hz, ePC.symm_apply_apply]
    exact inductionOn z (Sum.rec (fun w => (hePCm w).symm)
      fun _ => ((congr_arg (sCast hmm) hPCb).trans (sCast_base hmm)).trans hePCb.symm)
  exact adams_endgame hm jS qX u hujS hker hv_nz (hc₁.mul hc₂) hu2

end

/-! ## Section 5: Analytic Odd-Degree Theorem and Borsuk--Ulam -/

noncomputable section
open Quotient (inductionOn₂ sound)
open Set Filter Metric Finset ContinuousMap MeasureTheory
open scoped unitInterval
open Real (sqrt sq_sqrt sqrt_pos sqrt_nonneg sqrt_sq norm_eq_abs norm_of_nonneg)

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private def sphAntipodal (n : ℕ) : Setoid (Sph n) where
  r x y := x = y ∨ x = negSph n y
  iseqv := ⟨fun _ => .inl rfl, fun h => h.elim (.inl ·.symm) fun e => .inr (e ▸ Subtype.ext (neg_neg
    _).symm),
    by rintro _ _ _ (rfl | rfl) (rfl | rfl)
       exacts [.inl rfl, .inr rfl, .inr rfl, .inl (Subtype.ext (neg_neg _))]⟩
private abbrev SphOrbit (n : ℕ) : Type := Quotient (sphAntipodal n)
private instance (n : ℕ) : T2Space (SphOrbit n) := t2_of_sep fun p q =>
  inductionOn₂ p q fun x y hne => not_not.mp fun hall => by
    have heq (i j) : x.1 i * x.1 j = y.1 i * y.1 j := not_not.mp fun h =>
      hall ⟨⟨Quotient.lift (fun z : Sph n => z.1 i * z.1 j) fun _ _ r =>
        r.elim (· ▸ rfl) fun e => e.symm ▸ neg_mul_neg _ _,
        (by fun_prop : Continuous fun z : Sph n => z.1 i * z.1 j).quotient_lift _⟩, h⟩
    obtain ⟨i, hi⟩ : ∃ i, x.1 i ≠ 0 := not_forall.mp fun h => by simpa [h] using sph_sq x
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa [sq] using heq i i) with hs | hs
    · exact hne (sound (.inl (sExt fun j => mul_left_cancel₀ hi (hs ▸ heq i j))))
    · exact hne (sound (.inr (sExt fun j =>
        mul_left_cancel₀ hi ((heq i j).trans (by simp [hs, negSph])))))
private def piToEuc (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv
private lemma euc_coord_le {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) : |v i| ≤ ‖v‖ := by
  nlinarith [abs_nonneg (v i), sq_abs (v i), norm_nonneg v, (euc_sq v).symm ▸ single_le_sum (f
    := (v · ^ 2)) (fun _ _ => sq_nonneg _) (mem_univ i)]
private lemma euc_norm_lt_of_coord {n : ℕ} (hn : 1 ≤ n) {v : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hc : 0 < c) (h : ∀ i, |v i| < c / n) : ‖v‖ < c := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : ‖v‖ ^ 2 < c ^ 2 := ((euc_sq v).trans_lt <|
    sum_lt_sum_of_nonempty (g := fun _ => (c / n) ^ 2) ⟨⟨0, hn⟩, mem_univ _⟩ fun i _ =>
      sq_lt_sq.mpr (by rw [abs_of_pos (div_pos hc hn0)]; exact h i)).trans_le <|
    (by simp [div_pow]; field_simp [hn0.ne'] : _ = c ^ 2 / n).trans_le
      (div_le_self (sq_nonneg c) (by exact_mod_cast hn))
  nlinarith [norm_nonneg v]
private lemma ex_odd_c1 {k : ℕ} (h : C(Sph k, Sph k)) (hodd : ∀ x, h (negSph k x) =
    negSph k (h x)) : ∃ P : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ, ContDiff ℝ 1 P ∧ (∀ v, P (-v) = -P
    v) ∧
      ∀ x : Sph k, ‖piToEuc (k + 1) (P x.1.ofLp) - (h x).1‖ < 1 / 4 := by
  let pr (i : Fin (k + 1)) : C(Sph k, ℝ) := ⟨(·.1 i), by fun_prop⟩
  let A := Algebra.adjoin ℝ (range pr)
  have htop := subalgebra_topologicalClosure_eq_top_of_separatesPoints A fun _ _ hxy =>
    let ⟨i, hi⟩ := not_forall.mp (mt sExt hxy)
    ⟨pr i, ⟨pr i, Algebra.subset_adjoin (mem_range_self i), rfl⟩, hi⟩
  let ε : ℝ := 1 / 4 / (k + 1 : ℕ)
  have hcoord (j : Fin (k + 1)) : ∃ q : (Fin (k + 1) → ℝ) → ℝ, ContDiff ℝ 1 q ∧
      ∀ x : Sph k, |q x.1.ofLp - (h x).1 j| < ε := by
    obtain ⟨g, hgA, hgf⟩ := mem_closure_iff.mp
      (htop.symm ▸ Algebra.mem_top : (pr j).comp h ∈ A.topologicalClosure) ε (by positivity)
    obtain ⟨q, hqc, hqg⟩ : ∃ q : (Fin (k + 1) → ℝ) → ℝ, ContDiff ℝ 1 q ∧ ∀ x : Sph k, q x.1.ofLp = g
        x := Algebra.adjoin_induction
      (by rintro _ ⟨i, rfl⟩; exact ⟨(· i), contDiff_apply ℝ ℝ i, fun _ => rfl⟩)
      (fun c => ⟨fun _ => c, contDiff_const, fun _ => rfl⟩)
      (fun _ _ _ _ ⟨q₁, c₁, e₁⟩ ⟨q₂, c₂, e₂⟩ => ⟨q₁ + q₂, c₁.add c₂, fun _ => by simp [e₁, e₂]⟩)
      (fun _ _ _ _ ⟨q₁, c₁, e₁⟩ ⟨q₂, c₂, e₂⟩ => ⟨q₁ * q₂, c₁.mul c₂, fun _ => by simp [e₁, e₂]⟩) hgA
    exact ⟨q, hqc, fun x => by
      rw [hqg, ← Real.dist_eq, dist_comm]; exact (dist_apply_le_dist x).trans_lt hgf⟩
  choose q hqc hqb using hcoord
  refine ⟨fun v j => 2⁻¹ * (q j v - q j (-v)), contDiff_pi.mpr fun j =>
      contDiff_const.mul ((hqc j).sub ((hqc j).comp contDiff_neg)),
    fun v => funext fun _ => by dsimp; rw [neg_neg]; ring,
    fun x => euc_norm_lt_of_coord (Nat.succ_pos k) (by norm_num) fun j => abs_lt.mpr ?_⟩
  obtain ⟨h1l, h1u⟩ := abs_lt.mp (hqb j x); have h2' := hqb j (negSph k x); rw [hodd] at h2'
  obtain ⟨h2l, h2u⟩ := abs_lt.mp h2'
  rw [show (negSph k x).1.ofLp = -x.1.ofLp from rfl, show (negSph k (h x)).1 j = -(h x).1 j from
    rfl, sub_neg_eq_add] at h2l h2u
  exact ⟨by change -ε < 2⁻¹ * (q j x.1.ofLp - q j (-x.1.ofLp)) - (h x).1 j; linarith,
    by change 2⁻¹ * (q j x.1.ofLp - q j (-x.1.ofLp)) - (h x).1 j < ε; linarith⟩
private lemma sard_slab {N : ℕ} (hN : 1 ≤ N) (y₀ : Fin N → ℝ) (L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ))
    (hL : LinearMap.range L.toLinearMap ≠ ⊤) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume {y | ‖piToEuc N (y - y₀)‖ ≤ b ∧ ∃ u, ‖piToEuc N (y - y₀ - L u)‖ ≤ a} ≤
      ENNReal.ofReal ((2 : ℝ) ^ N * a * b ^ (N - 1)) := by
  classical
  let toE := piToEuc N; let i0 : Fin N := ⟨0, hN⟩
  let W := LinearMap.range (toE.toLinearMap.comp L.toLinearMap)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := Wᗮ) fun h =>
    hL <| LinearMap.range_eq_top.mpr fun z =>
      let ⟨u, hu⟩ := LinearMap.mem_range.mp
        ((Submodule.orthogonal_eq_bot_iff.mp h).symm ▸ Submodule.mem_top : toE z ∈ W)
      ⟨u, toE.injective hu⟩
  obtain ⟨ob, hob0⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin N)) (v := fun _ => ‖w‖⁻¹ • w) (s := {i0})
    ⟨fun _ => by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)],
      fun a b h => (h (Subtype.ext (a.2.trans b.2.symm))).elim⟩
  have hob (u) : @inner ℝ _ _ (ob i0) (toE (L u)) = 0 :=
    hob0 i0 rfl ▸ (Submodule.mem_orthogonal' W _).mp (Wᗮ.smul_mem _ hw) _ ⟨u, rfl⟩
  let iso (y : Fin N → ℝ) : Fin N → ℝ := (ob.repr (toE (y - y₀))).ofLp
  let hi (i : Fin N) := if i = i0 then a else b
  refine (measure_mono (t := iso ⁻¹' Icc (-hi) hi) ?_).trans ?_
  · rintro y ⟨hyb, u, hya⟩
    have hbd (i) : |iso y i| ≤ hi i := by
      dsimp only [iso, hi]; rw [ob.repr_apply_apply]; split_ifs with h
      · rw [h, show toE (y - y₀) = toE (y - y₀ - L u) + toE (L u) by rw [← map_add]; simp,
          inner_add_right, hob u, add_zero]
        exact (abs_real_inner_le_norm _ _).trans (by simpa [ob.orthonormal.1 i0] using hya)
      · exact (abs_real_inner_le_norm _ _).trans (by simpa [ob.orthonormal.1 i] using hyb)
    exact ⟨fun i => (abs_le.mp (hbd i)).1, fun i => (abs_le.mp (hbd i)).2⟩
  · have hvol : volume (iso ⁻¹' Icc (-hi) hi) = volume (Icc (-hi) hi) :=
      (((PiLp.volume_preserving_ofLp (Fin N)).comp ob.measurePreserving_repr).comp
        ((PiLp.volume_preserving_toLp (Fin N)).comp
          (measurePreserving_sub_right volume y₀))).measure_preimage
        isClosed_Icc.measurableSet.nullMeasurableSet
    rw [hvol, Real.volume_Icc_pi, ← mul_prod_erase _ _ (mem_univ i0)]
    simp only [hi, Pi.neg_apply, ↓reduceIte, sub_neg_eq_add]
    rw [prod_congr rfl (g := fun _ => ENNReal.ofReal (b + b)) fun _ hx => by
        rw [if_neg (mem_erase.mp hx).1], prod_const, card_erase_of_mem (mem_univ i0), card_fin,
      ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by linarith)]
    refine le_of_eq (congr_arg ENNReal.ofReal ?_)
    have h2N : (2 : ℝ) ^ N = 2 * 2 ^ (N - 1) := by
      conv_lhs => rw [show N = N - 1 + 1 by omega, pow_succ']
    rw [h2N, show b + b = 2 * b by ring, mul_pow]; ring1
private lemma sard_null {N : ℕ} (hN : 1 ≤ N) {f : (Fin N → ℝ) → Fin N → ℝ} {U K : Set (Fin N →
    ℝ)} (hUo : IsOpen U) (hKc : IsCompact K) (hKU : K ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    volume (f '' {w ∈ K | LinearMap.range (fderiv ℝ f w).toLinearMap ≠ ⊤}) = 0 := by
  classical
  have htoE (v : Fin N → ℝ) : ‖piToEuc N v‖ ≤ sqrt N * ‖v‖ := by
    have : ‖piToEuc N v‖ ^ 2 ≤ (sqrt N * ‖v‖) ^ 2 := by
      rw [euc_sq, mul_pow, sq_sqrt (Nat.cast_nonneg N)]
      refine (sum_le_sum (g := fun _ => ‖v‖ ^ 2) fun i _ => ?_).trans (by simp)
      simpa [piToEuc] using pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    nlinarith [norm_nonneg (piToEuc N v), mul_nonneg (sqrt_nonneg N) (norm_nonneg v)]
  obtain ⟨δ1, hδ1, hsub1⟩ := hKc.exists_thickening_subset_open hUo hKU
  let ρ := δ1 / 2; let K' := cthickening ρ K
  have hth : K' ⊆ U := (cthickening_subset_thickening' hδ1 (half_lt_self hδ1) K).trans hsub1
  have hK'c : IsCompact K' :=
    isCompact_of_isClosed_isBounded isClosed_cthickening hKc.isBounded.cthickening
  have hdfc := (hf.continuousOn_fderiv_of_isOpen hUo le_rfl).mono hth
  obtain ⟨M0, hM0⟩ := hK'c.exists_bound_of_continuousOn hdfc
  obtain ⟨R0, hR0⟩ := hKc.isBounded.subset_closedBall 0; let M := max M0 1; let R := max R0 1
  let C : ℝ := 2 ^ N * sqrt N ^ N * M ^ (N - 1) * (2 * R) ^ N; have hC : 0 < C := by positivity
  refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
  let η : ℝ := ε / C; have hη : 0 < η := div_pos (by exact_mod_cast hε) hC
  obtain ⟨δ0, hδ0, huc⟩ := uniformContinuousOn_iff.mp (hK'c.uniformContinuousOn_of_continuous hdfc)
    η hη
  have hδ : 0 < min δ0 ρ := lt_min hδ0 (half_pos hδ1)
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (2 * R / min δ0 ρ)
  have hm0 : (0 : ℝ) < m := (div_pos (by positivity) hδ).trans hm_gt
  have hm1 : 1 ≤ m := by exact_mod_cast hm0
  let s := 2 * R / m; have hs0 : 0 < s := div_pos (by positivity) hm0
  have hslt : s < min δ0 ρ := (div_lt_iff₀ hm0).mpr (by linarith [(div_lt_iff₀ hδ).mp hm_gt])
  let cube (t : Fin N → Fin m) : Set (Fin N → ℝ) :=
    Icc (fun i => -R + (t i).1 * s) (fun i => -R + ((t i).1 + 1) * s)
  let S := {w ∈ K | LinearMap.range (fderiv ℝ f w).toLinearMap ≠ ⊤}
  have hcov : f '' S ⊆ ⋃ t, f '' (cube t ∩ S) := fun _ ⟨w, hw, e⟩ => e ▸ by
    have hc (i) : ∃ q : Fin m, -R + q.1 * s ≤ w i ∧ w i ≤ -R + (q.1 + 1) * s := by
      have hwi : |w i| ≤ R := (norm_eq_abs _ ▸ norm_le_pi_norm w i).trans
        ((mem_closedBall_zero_iff.mp (hR0 hw.1)).trans (le_max_left _ _))
      obtain ⟨hlo, hhi⟩ := abs_le.mp hwi; let q := min (m - 1) ⌊(w i + R) / s⌋₊
      refine ⟨⟨q, by omega⟩, by
        have hd0 : 0 ≤ (w i + R) / s := div_nonneg (by linarith) hs0.le
        have hqle : (q : ℝ) ≤ (w i + R) / s :=
          (Nat.cast_le.mpr (min_le_right (m - 1) _)).trans (Nat.floor_le hd0)
        linarith [(le_div_iff₀ hs0).mp hqle], ?_⟩
      rcases lt_or_ge ⌊(w i + R) / s⌋₊ (m - 1) with hlt | hge
      · rw [show (q : ℝ) = (⌊(w i + R) / s⌋₊ : ℕ) from congr_arg _ (min_eq_right hlt.le)]
        linarith [(div_lt_iff₀ hs0).mp (Nat.lt_floor_add_one ((w i + R) / s))]
      · rw [show ((q : ℕ) : ℝ) + 1 = m by
          dsimp [q]; rw [min_eq_left hge]; exact_mod_cast Nat.sub_add_cancel hm1]
        dsimp [s]; rw [mul_div_cancel₀ _ hm0.ne']; linarith
    choose t ht using hc
    exact mem_iUnion.mpr ⟨t, w, ⟨⟨fun i => (ht i).1, fun i => (ht i).2⟩, hw⟩, rfl⟩
  refine ((measure_mono hcov).trans (measure_iUnion_fintype_le _ _)).trans ((sum_le_sum (g := fun _
    => ENNReal.ofReal (η * C / (m : ℝ) ^ N)) fun t _ => ?_).trans ?_)
  · rcases (cube t ∩ S).eq_empty_or_nonempty with he | ⟨w, hwc, hwK, hwL⟩; · simp [he]
    have hcd {x} (hx : x ∈ cube t) : ‖x - w‖ ≤ s := (pi_norm_le_iff_of_nonneg hs0.le).mpr fun i =>
      have hx1 : -R + (t i).1 * s ≤ x i := hx.1 i; have hx2 : x i ≤ -R + ((t i).1 + 1) * s := hx.2 i
      have hw1 : -R + (t i).1 * s ≤ w i := hwc.1 i
      have hw2 : w i ≤ -R + ((t i).1 + 1) * s := hwc.2 i
      abs_le.mpr ⟨by dsimp; rw [add_one_mul] at hw2; linarith,
        by dsimp; rw [add_one_mul] at hx2; linarith⟩
    have hcK {x} (hx : x ∈ cube t) : x ∈ K' := closedBall_subset_cthickening hwK ρ
      (mem_closedBall.mpr ((hcd hx).trans (hslt.le.trans (min_le_right _ _))))
    have hfd z (hz : z ∈ cube t) : DifferentiableAt ℝ f z :=
      (hf.contDiffAt (hUo.mem_nhds (hth (hcK hz)))).differentiableAt one_ne_zero
    refine (measure_mono ?_).trans ((sard_slab hN (f w) _ hwL (a := sqrt N * (η * s))
      (b := sqrt N * (M * s)) (by positivity) (by positivity)).trans
        (le_of_eq (congr_arg ENNReal.ofReal ?_)))
    · rintro _ ⟨x, ⟨hxc, _⟩, rfl⟩
      exact ⟨(htoE _).trans (mul_le_mul_of_nonneg_left (((convex_Icc _
          _).norm_image_sub_le_of_norm_fderiv_le hfd (fun _ hz => (hM0 _ (hcK hz)).trans
          (le_max_left _ _)) hwc hxc).trans
            (mul_le_mul_of_nonneg_left (hcd hxc) (by positivity))) (sqrt_nonneg _)), x - w,
        (htoE _).trans (mul_le_mul_of_nonneg_left
          (((convex_Icc _ _).norm_image_sub_le_of_norm_fderiv_le' hfd (fun _ hz => by
            simpa [dist_eq_norm] using (huc _ (hcK hz) w (hcK hwc) ((hcd hz).trans_lt (hslt.trans_le
              (min_le_left _ _)))).le) hwc hxc).trans
            (mul_le_mul_of_nonneg_left (hcd hxc) hη.le)) (sqrt_nonneg _))⟩
    · have p1 (x : ℝ) : x * x ^ (N - 1) = x ^ N := by
        conv_rhs => rw [show N = N - 1 + 1 by omega, pow_succ']
      calc (2 : ℝ) ^ N * (sqrt N * (η * s)) * (sqrt N * (M * s)) ^ (N - 1)
          = η * (2 ^ N * (sqrt N * sqrt N ^ (N - 1)) * M ^ (N - 1) *
              (2 * R * (2 * R) ^ (N - 1))) / (m * (m : ℝ) ^ (N - 1)) := by
              simp only [s, mul_pow, div_pow]; ring
        _ = η * C / (m : ℝ) ^ N := by rw [p1, p1, p1]
  · simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Nat.cast_pow,
      mul_div_cancel₀ _ (pow_ne_zero N hm0.ne'), div_mul_cancel₀ _ hC.ne',
      ENNReal.ofReal_coe_nnreal, zero_add]
private lemma ex_odd_reg {m : ℕ} (h : C(Sph (2 * m), Sph (2 * m))) (hodd : ∀ x, h (negSph
    (2 * m) x) = negSph (2 * m) (h x)) : ∃ G : C(EuclideanSpace ℝ (Fin (2 * m + 1)), EuclideanSpace
    ℝ (Fin (2 * m + 1))), (∀ v, G (-v) = -G v) ∧ (∀ x : Sph (2 * m), ‖G x.1 - (h x).1‖ < 1 / 2) ∧
      ∀ z, ‖z‖ ≤ 1 → G z = 0 → ∃ L : EuclideanSpace ℝ (Fin (2 * m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin
        (2 * m + 1)), ∀ c > (0 : ℝ), ∃ r > (0 : ℝ), ∀ w,
          ‖w‖ < r → ‖G (z + w) - L w‖ ≤ c * ‖w‖ := by
  classical
  let n := 2 * m + 1; have hn : 1 ≤ n := Nat.succ_pos _; let toE := piToEuc n
  obtain ⟨P, hPc, hPodd, hPh⟩ := ex_odd_c1 h hodd
  let M₀ := LinearMap.toMatrix' (fderiv ℝ P 0).toLinearMap
  let q : Polynomial ℝ := ∑ g : Equiv.Perm (Fin n), Equiv.Perm.sign g •
    ∏ j, (Polynomial.C (M₀ (g j) j) + if g j = j then Polynomial.X else 0)
  have hqe (s : ℝ) : q.eval s = (M₀ + s • 1).det := by
    simp only [q, Matrix.det_apply, Polynomial.eval_finsetSum, Polynomial.eval_smul,
      Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_C, apply_ite (Polynomial.eval s),
      Polynomial.eval_X, Polynomial.eval_zero, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]; rfl
  have hq0 : q ≠ 0 := fun e => by
    obtain ⟨δ, hδ, h0⟩ := Metric.continuousAt_iff.mp (show ContinuousAt
      (fun s : ℝ => (s • M₀ + 1).det) 0 by simp only [Matrix.det_apply]; fun_prop) 1 one_pos
    have hs := h0 (x := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
    have hd : ((δ / 2) • M₀ + 1).det = 0 := by
      have := congr_arg ((δ / 2) ^ n * ·) ((hqe (δ / 2)⁻¹).symm.trans
        (by rw [e, Polynomial.eval_zero]))
      rwa [mul_zero, ← Fintype.card_fin n, ← Matrix.det_smul, smul_add,
        smul_inv_smul₀ (half_pos hδ).ne'] at this
    simp [hd] at hs
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (8 * n + ∑ r ∈ q.roots.toFinset, |r|⁻¹)
  have hs0 : 0 ≤ ∑ r ∈ q.roots.toFinset, |r|⁻¹ := sum_nonneg fun _ _ => by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let t₀ : ℝ := (k₀ : ℝ)⁻¹; let η : ℝ := 1 / (8 * (n : ℝ) ^ 2)
  have ht₀ : 0 < t₀ ∧ t₀ < 1 / (8 * n) := ⟨inv_pos.mpr (by linarith),
    (inv_lt_comm₀ (by linarith) (by positivity)).mpr (by rw [one_div, inv_inv]; linarith)⟩
  have hstep (k : ℕ) (hk : k ≤ n) : ∃ F : (Fin n → ℝ) → Fin n → ℝ, ContDiff ℝ 1 F ∧
      (∀ u, F (-u) = -F u) ∧ (∀ u, ‖u‖ ≤ 1 → ∀ l, |F u l - (P u l + t₀ * u l)| ≤ k * η) ∧
      ∀ u, ‖u‖ ≤ 1 → (∀ j : Fin n, k ≤ j.1 → u j = 0) → F u = 0 →
        Function.Surjective (fderiv ℝ F u) := by
    induction k with
    | zero =>
      refine ⟨fun u => P u + t₀ • u, hPc.add (contDiff_id.const_smul t₀),
        fun u => by simp [hPodd]; abel, fun _ _ _ => by simp, fun u _ hu _ => ?_⟩
      obtain rfl : u = 0 := funext fun j => hu j j.1.zero_le
      have hdP := ((hPc.differentiable one_ne_zero 0).hasFDerivAt.add
        ((hasFDerivAt_id (0 : Fin n → ℝ)).const_smul t₀)).fderiv
      rw [show fderiv ℝ (fun v => P v + t₀ • v) 0 = _ from hdP]
      refine LinearMap.injective_iff_surjective.mp fun v₁ v₂ hv => sub_eq_zero.mp <| not_not.mp fun
        hne => ?_
      have hd0 : (M₀ + t₀ • 1).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp
        ⟨v₁ - v₂, hne, by simpa [M₀, Matrix.add_mulVec, LinearMap.toMatrix'_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, smul_sub, add_sub_add_comm]
          using (sub_eq_zero.mpr hv)⟩
      have hmem : t₀ ∈ q.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq0).mpr ((hqe t₀).trans hd0))
      have := single_le_sum (f := fun r : ℝ => |r|⁻¹) (fun _ _ => by positivity) hmem
      rw [abs_of_pos ht₀.1, inv_inv] at this; linarith
    | succ k ih =>
      obtain ⟨F, hFc, hFo, hFb, hFs⟩ := ih (Nat.le_of_succ_le hk); let i : Fin n := ⟨k, hk⟩
      let φ (u : Fin n → ℝ) : Fin n → ℝ := -(u i ^ 3)⁻¹ • F u
      let bad := ⋃ r : ℕ, φ '' {u ∈ closedBall (0 : Fin n → ℝ) 1 ∩ {u | ((r : ℝ) + 1)⁻¹ ≤ |u i|} |
        LinearMap.range (fderiv ℝ φ u).toLinearMap ≠ ⊤}
      have hbn : volume bad = 0 := measure_iUnion_null fun r => sard_null hn
        (isOpen_ne.preimage (continuous_apply i)) ((isCompact_closedBall 0 1).inter_right
          (isClosed_le continuous_const (continuous_abs.comp (continuous_apply i))))
        (fun u hu (h0 : u i = 0) => by
          linarith [show ((r : ℝ) + 1)⁻¹ ≤ 0 by simpa [h0] using hu.2,
            show (0 : ℝ) < ((r : ℝ) + 1)⁻¹ by positivity])
        (((((contDiff_apply ℝ ℝ i).pow 3).contDiffOn.inv fun _ h => pow_ne_zero 3 h).neg).smul
          hFc.contDiffOn)
      let box : Set (Fin n → ℝ) := Set.univ.pi fun _ => Icc (-η) η
      have hbp : volume box ≠ 0 := by
        rw [MeasureTheory.volume_pi, Measure.pi_pi]; simp only [Real.volume_Icc, sub_neg_eq_add,
          ← two_mul, prod_const, card_univ, Fintype.card_fin]
        exact pow_ne_zero n (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      obtain ⟨a, hab, han⟩ := nonempty_of_measure_ne_zero (s := box \ bad)
        (by rwa [measure_sdiff_null hbn])
      refine ⟨fun u => F u + u i ^ 3 • a, hFc.add (((contDiff_apply ℝ ℝ i).pow 3).smul
        contDiff_const),
        fun u => by ext l; simp [hFo]; ring, fun u hu l => ?_,
        fun u hu hj hF' => ?_⟩
      · have h1 : |u i ^ 3 * a l| ≤ η := by
          rw [abs_mul, abs_pow]
          exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) ((norm_eq_abs _ ▸ norm_le_pi_norm u
            i).trans hu)) (abs_le.mpr (hab l trivial)) (abs_nonneg _) zero_le_one).trans_eq (one_mul
            _)
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_right_comm, Nat.cast_succ,
          add_one_mul] using (abs_add_le (F u l - _) _).trans (add_le_add (hFb u hu l) h1)
      · let pr : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
        let L' := fderiv ℝ F u + ((3 * u i ^ 2) • pr).smulRight a
        have hcb : HasFDerivAt (fun v : Fin n → ℝ => v i ^ 3) ((3 * u i ^ 2) • pr) u :=
          (pr.hasFDerivAt.pow 3).congr_fderiv (ContinuousLinearMap.ext fun _ => by simp [pr])
        rw [show (fun v => F v + v i ^ 3 • a) = F + fun v => v i ^ 3 • a from rfl,
          ((hFc.differentiable one_ne_zero u).hasFDerivAt.add (hcb.smul_const a)).fderiv]
        by_cases hui : u i = 0
        · simpa [hui] using hFs u hu (fun j hjk => if e : j.1 = k then
            (show j = i from Fin.ext e) ▸ hui else hj j (by omega)) (by simpa [hui] using hF')
        have hFu : F u = -(u i ^ 3 • a) := eq_neg_of_add_eq_zero_left hF'
        have h3 : u i ^ 3 ≠ 0 := pow_ne_zero 3 hui
        have hdφ : HasFDerivAt φ (-(u i ^ 3)⁻¹ • L') u :=
          ((((hasDerivAt_inv h3).comp_hasFDerivAt u hcb).neg).smul (hFc.differentiable one_ne_zero
            u).hasFDerivAt).congr_fderiv <|
            ContinuousLinearMap.ext fun v => funext fun l => by
              simp [L', pr, hFu]; field_simp [hui]
        obtain ⟨r, hr⟩ := exists_nat_gt |u i|⁻¹
        by_contra hns; refine han <| mem_iUnion.mpr ⟨r, u, ⟨⟨mem_closedBall_zero_iff.mpr hu,
          inv_le_of_inv_le₀ (abs_pos.mpr hui) (hr.le.trans (by linarith))⟩,
          fun htop => hns fun y => ?_⟩, by simp [φ, hFu, smul_smul, inv_mul_cancel₀ h3]⟩
        obtain ⟨v, hv⟩ := LinearMap.range_eq_top.mp htop (-(u i ^ 3)⁻¹ • y)
        exact ⟨v, smul_right_injective _ (neg_ne_zero.mpr (inv_ne_zero h3))
          (by simpa [hdφ.fderiv, L'] using hv)⟩
  obtain ⟨F, hFc, hFo, hFb, hFs⟩ := hstep n le_rfl
  have hpi {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 1) : ‖toE.symm v‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => (euc_coord_le v j).trans hv
  refine ⟨⟨fun v => toE (F (toE.symm v)), toE.continuous.comp (hFc.continuous.comp
      toE.symm.continuous)⟩,
    fun v => by simp [hFo], fun x => ?_, fun z hz1 hGz => ?_⟩
  · have hx1 : ‖x.1‖ = 1 := norm_eq_of_mem_sphere x
    have hdf : ‖toE (F (toE.symm x.1) - P (toE.symm x.1))‖ < 1 / 4 :=
      euc_norm_lt_of_coord hn (by norm_num) fun l => by
        have hb : |F (toE.symm x.1) l - (P (toE.symm x.1) l + t₀ * x.1 l)| ≤ n * η :=
          hFb (toE.symm x.1) (hpi hx1.le) l
        have htx : |t₀ * x.1 l| < 1 / (8 * n) := by
          rw [abs_mul, abs_of_pos ht₀.1]
          exact (mul_le_of_le_one_right ht₀.1.le ((euc_coord_le x.1 l).trans hx1.le)).trans_lt ht₀.2
        have hne : (n : ℝ) * η = 1 / (8 * n) := by
          dsimp [η]; field_simp [show (n : ℝ) ≠ 0 by positivity]
        change |F (toE.symm x.1) l - P (toE.symm x.1) l| < 1 / 4 / n
        linarith [abs_sub_le (F (toE.symm x.1) l) (P (toE.symm x.1) l + t₀ * x.1 l) (P (toE.symm
          x.1) l), show |P (toE.symm x.1) l + t₀ * x.1 l - P (toE.symm x.1) l| =
          |t₀ * x.1 l| by rw [add_sub_cancel_left],
          show 1 / (8 * (n : ℝ)) + 1 / (8 * n) = 1 / 4 / n by ring]
    have h1 : ‖toE (P (toE.symm x.1)) - (h x).1‖ < 1 / 4 := hPh x
    change ‖toE (F (toE.symm x.1)) - (h x).1‖ < 1 / 2
    rw [show toE (F (toE.symm x.1)) - (h x).1 = toE (F (toE.symm x.1) - P (toE.symm x.1)) +
      (toE (P (toE.symm x.1)) - (h x).1) by rw [map_sub]; abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  · have hsu := toE.surjective.comp ((hFs _ (hpi hz1) (fun j h => (h.not_gt j.2).elim)
      (toE.injective (hGz.trans (map_zero toE).symm))).comp toE.symm.surjective)
    let L0 := toE.toContinuousLinearMap.comp
      ((fderiv ℝ F (toE.symm z)).comp toE.symm.toContinuousLinearMap)
    have hfd : HasFDerivAt (fun v => toE (F (toE.symm v))) L0 z := toE.hasFDerivAt.comp z
      ((hFc.differentiable one_ne_zero _).hasFDerivAt.comp z toE.symm.hasFDerivAt)
    refine ⟨(LinearEquiv.ofBijective L0.toLinearMap ⟨LinearMap.injective_iff_surjective.mpr hsu,
      hsu⟩).toContinuousLinearEquiv, fun c hc => ?_⟩
    obtain ⟨r, hr, hdf⟩ := Metric.eventually_nhds_iff.mp (hfd.isLittleO.bound hc)
    exact ⟨r, hr, fun w hw => by
      have hw' := hdf (y := z + w) (by rw [dist_eq_norm, add_sub_cancel_left]; exact hw)
      have h0 : toE (F (toE.symm z)) = 0 := hGz
      change ‖toE (F (toE.symm (z + w))) - L0 w‖ ≤ c * ‖w‖
      simpa only [h0, sub_zero, add_sub_cancel_left] using hw'⟩

/-! ### Wedge Additivity, Radial Folding, and Odd `K`-Theoretic Degree -/

private lemma kMap_wedge_sum {m : ℕ} (hm : 1 ≤ m) {X ι : Type} [TopologicalSpace X] [CompactSpace
    X] (s₀ : Sph (2 * m)) (s : Finset ι) (g : ι → C(X, Sph (2 * m))) (f : C(X, Sph (2 * m))) (hdisj
    : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, g i x = s₀ ∨ g j x = s₀) (hsupp : ∀ x, (∀ i ∈ s, g i x = s₀) →
    f x = s₀) (heq : ∀ i ∈ s, ∀ x, g i x ≠ s₀ → f x = g i x) : kMap f (bGen m) = ∑ i ∈ s, kMap (g
    i) (bGen m) := by
  classical
  have hc0 {Y} [TopologicalSpace Y] [CompactSpace Y] (c : C(Y, Sph (2 * m))) (hc : ∀ y, c y = s₀) :
      kMap c (bGen m) = 0 := kMap_eq_zero_of_avoid (by omega) c (negSph _ s₀) (fun y e => by
    rw [hc y] at e; have : s₀.1 = 0 := PiLp.ext fun i =>
      add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp (congr_arg (·.1 i) e))
    simpa [this] using norm_eq_of_mem_sphere s₀) (bGen_mem m)
  have htwo (a b c : C(X, Sph (2 * m))) (hd : ∀ x, a x = s₀ ∨ b x = s₀)
      (hfg : ∀ x, (a x = s₀ → c x = b x) ∧ (b x = s₀ → c x = a x)) :
      kMap c (bGen m) = kMap a (bGen m) + kMap b (bGen m) := by
    let S := Sph (2 * m); let W := wSet s₀ s₀
    have : CompactSpace W := isCompact_iff_compactSpace.mp (isClosed_wedge s₀ s₀).isCompact
    let fold : C(W, S) := ⟨fun w => if w.1.1 = s₀ then w.1.2 else w.1.1,
      continuous_ite_closed (A := {w : W | w.1.1 = s₀}) (B := {w : W | w.1.2 = s₀})
        (isClosed_eq (by fun_prop) continuous_const) (isClosed_eq (by fun_prop) continuous_const)
        (fun w => mem_wedge_iff.mp w.2) (by fun_prop) (by fun_prop)
        fun _ h1 h2 => h2.trans h1.symm⟩
    let i1 : C(S, W) := ⟨fun x => ⟨(x, s₀), mem_wedge_iff.mpr (.inr rfl)⟩, by fun_prop⟩
    let i2 : C(S, W) := ⟨fun y => ⟨(s₀, y), mem_wedge_iff.mpr (.inl rfl)⟩, by fun_prop⟩
    let Δ := kMap fold (bGen m) -
      (kMap ⟨(·.1.1), by fun_prop⟩ (bGen m) + kMap ⟨(·.1.2), by fun_prop⟩ (bGen m))
    have hi1 : kMap i1 Δ = 0 := by
      dsimp only [Δ]; rw [map_sub, map_add, kMap_comp, kMap_comp, kMap_comp,
        hc0 ((⟨(·.1.2), by fun_prop⟩ : C(W, S)).comp i1) fun _ => rfl, add_zero,
        show fold.comp i1 = .id S from ext fun _ => by
          dsimp [fold, i1]; split_ifs <;> simp_all]; exact sub_self _
    have hA : IsClosed {w : W | w.1.2 = s₀} := isClosed_eq (by fun_prop) continuous_const
    obtain ⟨q, hq, hΔ⟩ := (exact_col hA Δ).mp <| by
      rw [show inMap _ = i1.comp ⟨(·.1.1.1), by fun_prop⟩ from ext fun w =>
        Subtype.ext (Prod.ext rfl w.2), ← kMap_comp, hi1, map_zero]
    have hi2 : kMap i2 Δ = 0 := by
      dsimp only [Δ]; rw [map_sub, map_add, kMap_comp, kMap_comp, kMap_comp,
        hc0 ((⟨(·.1.1), by fun_prop⟩ : C(W, S)).comp i2) fun _ => rfl, zero_add,
        show fold.comp i2 = .id S from ext fun _ => if_pos rfl]; exact sub_self _
    have hq0 : q = 0 := by
      refine kMap_col_inj (i1.comp ⟨(·.1.1), by fun_prop⟩) (fun _ => rfl)
        (fun _ h => Subtype.ext (Prod.ext rfl h.symm)) hq ?_
      rw [show cMap W _ = (cMap W _).comp (i2.comp ⟨(·.1.2), by fun_prop⟩) from
          ext fun w => (mem_wedge_iff.mp w.2).elim
            (fun h => congr_arg _ (Subtype.ext (Prod.ext h rfl)))
            fun h => (cMap_in (A := {w : W | w.1.2 = s₀}) h).trans
              (cMap_in (A := {w : W | w.1.2 = s₀}) (show (i2 w.1.2).1.2 = s₀ from h)).symm,
        ← kMap_comp, ← kMap_comp, hΔ, hi2, map_zero]
    let ab : C(X, W) := ⟨fun x => ⟨(a x, b x), mem_wedge_iff.mpr (hd x)⟩, by fun_prop⟩
    have h0 := congr_arg (kMap ab) (by rw [← hΔ, hq0, map_zero] : Δ = 0)
    simp only [Δ, map_sub, map_add, kMap_comp, map_zero, show fold.comp ab = c from
      ext fun x => by
        dsimp [fold, ab]; split_ifs with h
        exacts [((hfg x).1 h).symm, ((hfg x).2 ((hd x).resolve_left h)).symm]] at h0
    exact sub_eq_zero.mp h0
  induction s using Finset.induction_on generalizing f with
  | empty => exact hc0 f fun x => hsupp x (by simp)
  | @insert a t ha ih =>
    have hda {i} (hi : i ∈ t) (x) :=
      hdisj a (mem_insert_self a t) i (mem_insert_of_mem hi) (fun e => ha (e ▸ hi)) x
    have hBt : IsClosed {x | ∀ i ∈ t, g i x = s₀} := by
      rw [show {x | ∀ i ∈ t, g i x = s₀} = ⋂ (i) (_ : i ∈ t), {x | g i x = s₀} by ext; simp]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (g i).2 continuous_const
    let f' : C(X, Sph (2 * m)) := ⟨fun x => if g a x = s₀ then f x else s₀,
      continuous_ite_closed (A := {x | g a x = s₀}) (isClosed_eq (g a).2 continuous_const) hBt (fun
        x => Classical.or_iff_not_imp_left.mpr fun h i hi => (hda hi x).resolve_left h)
        f.2 continuous_const fun x h1 h2 =>
          hsupp x fun i hi => (Finset.mem_insert.mp hi).elim (· ▸ h1) (h2 i)⟩
    rw [sum_insert ha, ← ih f' (fun i hi j hj => hdisj i (mem_insert_of_mem hi) j (mem_insert_of_mem
      hj))
      (fun x hx => by dsimp [f']; split_ifs with h
                      exacts [hsupp x fun i hi => (Finset.mem_insert.mp hi).elim (· ▸ h) (hx i),
                        rfl])
      fun i hi x hgi => (if_pos ((hda hi x).resolve_right hgi)).trans
        (heq i (mem_insert_of_mem hi) x hgi)]
    exact htwo (g a) f' f (fun x => if h : g a x = s₀ then .inl h else .inr (if_neg h)) fun x =>
      ⟨fun h => (if_pos h).symm, fun h => if hga : g a x = s₀ then
        ((if_pos hga).symm.trans h).trans hga.symm else heq a (mem_insert_self a t) x hga⟩
private def nPole (k : ℕ) : Sph k := sMk (fun i => if i = .last k then 1 else 0) (by simp)
private def unitSph {k : ℕ} (F : C(EuclideanSpace ℝ (Fin (k + 1)), EuclideanSpace ℝ (Fin (k +
    1)))) (hnz : ∀ u : Sph k, F u.1 ≠ 0) : C(Sph k, Sph k) :=
  have fc : Continuous fun u : Sph k => F u.1 := F.2.comp continuous_subtype_val
  ⟨fun u => ⟨‖F u.1‖⁻¹ • F u.1, mem_sphere_zero_iff_norm.mpr <| by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hnz u))]⟩,
    ((fc.norm.inv₀ fun u => norm_ne_zero_iff.mpr (hnz u)).smul fc).subtype_mk _⟩
private def radFold {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (v : EuclideanSpace ℝ (Fin (k + 1))) : Sph (k +
    1) :=
  let t := min 1 (‖v‖ / δ)
  sMk (Fin.lastCases (2 * t ^ 2 - 1) fun i => 2 / δ * sqrt (1 - t ^ 2) * v i) (by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_pow,
      ← mul_sum, ← euc_sq]
    have ht : 0 ≤ t ∧ t ≤ 1 := ⟨le_min zero_le_one (by positivity), min_le_left ..⟩
    rw [sq_sqrt (by nlinarith [ht.1, ht.2])]; rcases le_or_gt (‖v‖ / δ) 1 with h | h
    · rw [show t = ‖v‖ / δ from min_eq_right h]; field_simp [hδ.ne']; ring
    · rw [show t = 1 from min_eq_left h.le]; ring)
private lemma cont_radFoldSph {k : ℕ} {Z : Type} [TopologicalSpace Z] {fd : Z → ℝ} {fF : Z →
    EuclideanSpace ℝ (Fin (k + 1))} (hfd : Continuous fd) (hd : ∀ z, 0 < fd z) (hfF : Continuous fF)
    : Continuous fun z => radFold (hd z) (fF z) :=
  have ht : Continuous fun z => min 1 (‖fF z‖ / fd z) :=
    continuous_const.min (hfF.norm.div hfd fun z => (hd z).ne')
  (cEucMk <| Fin.lastCases (by
      simp only [Fin.lastCases_last]
      exact (continuous_const.mul (ht.pow 2)).sub continuous_const) fun i => by
    simp only [Fin.lastCases_castSucc]
    exact ((continuous_const.div hfd fun z => (hd z).ne').mul
      (continuous_const.sub (ht.pow 2)).sqrt).mul
      ((PiLp.continuous_apply 2 _ i).comp hfF)).subtype_mk _
private lemma radFold_ge {k : ℕ} {δ : ℝ} (hδ : 0 < δ) {v : EuclideanSpace ℝ (Fin (k + 1))} (hv
    : δ ≤ ‖v‖) : radFold hδ v = nPole (k + 1) := sExt <|
  have ht : min 1 (‖v‖ / δ) = 1 := min_eq_left ((one_le_div hδ).mpr hv)
  Fin.lastCases (by simp [radFold, ht, nPole]; norm_num)
    fun i => by simp [radFold, ht, nPole, (Fin.castSucc_lt_last i).ne]
private def initV {k : ℕ} (v : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin k) := eMk
    fun i => v i.castSucc
private lemma cInitVec (k : ℕ) : Continuous (initV (k := k)) :=
  cEucMk fun i => PiLp.continuous_apply 2 _ i.castSucc
private lemma initV_sph {k : ℕ} (y : Sph (k + 1)) : ‖initV y.1‖ ^ 2 = 1 - y.1 (.last (k +
    1)) ^ 2 := by
  have hs := sph_sq y; rw [Fin.sum_univ_castSucc] at hs
  have hi : ‖initV y.1‖ ^ 2 = ∑ i : Fin (k + 1), y.1 i.castSucc ^ 2 := euc_sq _; linarith
private def hGlue {k : ℕ} {Z : Type} [TopologicalSpace Z] (fy : C(Z, Sph (k + 1))) (fd : Z → ℝ)
    (hfd : Continuous fd) (hd : ∀ z, 0 < fd z) (fF : Z → EuclideanSpace ℝ (Fin (k + 1))) (hfF :
    Continuous fF) (hbd : ∀ z, ‖initV (fy z).1‖ = 1 → fd z ≤ ‖fF z‖) : C(Z, Sph (k + 1)) :=
  ⟨fun z => if (fy z).1 (.last (k + 1)) ≤ 0 then radFold (hd z) (fF z) else nPole (k + 1),
    Continuous.if_le (cont_radFoldSph hfd hd hfF) continuous_const (by fun_prop) continuous_const
      fun z hz => radFold_ge (hd z) <| hbd z <| by
        nlinarith [hz ▸ initV_sph (fy z), norm_nonneg (initV (fy z).1)]⟩
private def hFold {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (F : C(EuclideanSpace ℝ (Fin (k + 1)),
    EuclideanSpace ℝ (Fin (k + 1)))) (hbd : ∀ u, ‖u‖ = 1 → δ ≤ ‖F u‖) : C(Sph (k + 1), Sph (k + 1))
    := hGlue (.id _) (fun _ => δ) continuous_const (fun _ => hδ) (fun y => F (initV y.1))
    (F.2.comp ((cInitVec _).comp continuous_subtype_val)) fun _ => hbd _
private lemma hFold_susp {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (F : C(EuclideanSpace ℝ (Fin (k +
    1)), EuclideanSpace ℝ (Fin (k + 1)))) (h0 : F 0 = 0) (hnz : ∀ u : Sph k, F u.1 ≠ 0) (hhom : ∀ r
    : ℝ, 0 < r → ∀ u, ‖u‖ = 1 → F (r • u) = r • F u) (hbd : ∀ u, ‖u‖ = 1 → δ ≤ ‖F u‖) :
    MapsHomotopic (hFold hδ F hbd) (uSusp (unitSph F hnz)) := by
  let g := unitSph F hnz
  obtain ⟨H, hH0, hH1⟩ := sph_geo_hom (f := hFold hδ F hbd) (g := uSusp g)
    fun y hy => by
      set yl := y.1 (.last (k + 1)); set v := initV y.1
      have hlast := congr_arg (· (.last (k + 1))) hy
      simp only [PiLp.add_apply, PiLp.zero_apply, freeSusp_last, hFold, hGlue, coe_mk,
        id_apply] at hlast
      by_cases hle : yl ≤ 0; swap
      · change ((if yl ≤ 0 then _ else _) : Sph (k + 1)).1 _ + yl = 0 at hlast
        rw [if_neg hle] at hlast; simp [nPole] at hlast; linarith [not_le.mp hle]
      change ((if yl ≤ 0 then _ else _) : Sph (k + 1)).1 _ + yl = 0 at hlast
      rw [if_pos hle] at hlast; have hr2 : ‖v‖ ^ 2 = 1 - yl ^ 2 := initV_sph y
      have hyl : yl ≠ -1 := fun e => by
        have hv0 : v = 0 := norm_eq_zero.mp (by rw [e] at hr2; nlinarith [norm_nonneg v])
        change (radFold hδ (F v)).1 _ + yl = 0 at hlast; simp [hv0, h0, radFold, e] at hlast
      have hr : 0 < ‖v‖ := norm_pos_iff.mpr fun e =>
        (sq_eq_one_iff.mp (by simp [e] at hr2; linarith : yl ^ 2 = 1)).elim
          (fun h1 => by linarith) hyl
      by_cases hge : δ ≤ ‖F v‖
      · change (radFold hδ (F v)).1 _ + yl = 0 at hlast
        rw [radFold_ge hδ hge] at hlast; simp [nPole] at hlast; exact hyl (by linarith)
      have hlt : ‖F v‖ / δ < 1 := (div_lt_one hδ).mpr (lt_of_not_ge hge)
      let u : Sph k := ⟨‖v‖⁻¹ • v,
        mem_sphere_zero_iff_norm.mpr (by simp [norm_smul, inv_mul_cancel₀ hr.ne'])⟩
      have hFu : F v = (‖v‖ * ‖F u.1‖) • (g u).1 := by
        conv_lhs => rw [show v = ‖v‖ • u.1 by simp [u, smul_smul, mul_inv_cancel₀ hr.ne'], hhom ‖v‖
          hr u.1 (mem_sphere_zero_iff_norm.mp u.2)]
        simp [g, unitSph, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hnz u))]
      obtain ⟨i, hgi⟩ : ∃ i, (g u).1 i ≠ 0 := not_forall.mp fun ha => by
        have hs := sph_sq (g u); simp [ha] at hs
      have hsq : sqrt (1 - yl ^ 2) = ‖v‖ := hr2 ▸ sqrt_sq hr.le
      have hsl : sSlice y = u := sExt fun _ => by
        dsimp [sSlice]; rw [dif_neg (hsq.symm ▸ hr.ne'), sphMk_apply, hsq]
        exact div_eq_inv_mul _ _
      have hc := congr_arg (· i.castSucc) hy
      simp only [PiLp.add_apply, PiLp.zero_apply, freeSusp_castSucc, hsl, show sqrt (1 - y.1
        (.last (k + 1)) ^ 2) = ‖v‖ from hsq] at hc
      change ((if yl ≤ 0 then _ else _) : Sph (k + 1)).1 i.castSucc + _ = 0 at hc
      rw [if_pos hle] at hc
      rw [show (radFold hδ (F v)).1 i.castSucc = 2 / δ * sqrt (1 - min 1 (‖F v‖ / δ) ^ 2) * (F v)
          i from
            by simp [radFold],
        show (F v) i = ‖v‖ * ‖F u.1‖ * (g u).1 i by rw [hFu]; simp [mul_assoc]] at hc
      have hpos : 0 < 2 / δ * sqrt (1 - min 1 (‖F v‖ / δ) ^ 2) * (‖v‖ * ‖F u.1‖) + ‖v‖ :=
        add_pos (mul_pos (mul_pos (by positivity) (sqrt_pos.mpr (by
          rw [min_eq_right hlt.le]; nlinarith [div_nonneg (norm_nonneg (F v)) hδ.le])))
          (mul_pos hr (norm_pos_iff.mpr (hnz u)))) hr
      exact hgi ((mul_eq_zero.mp (by linear_combination hc : _ * (g u).1 i = 0)).resolve_left
        hpos.ne')
  exact ⟨H, hH0, hH1⟩
private def cutFold {k : ℕ} {Z : Type} [TopologicalSpace Z] {δ r : ℝ} (hδ : 0 < δ) (w₀ :
    EuclideanSpace ℝ (Fin (k + 1))) (hw : ‖w₀‖ + r < 1) (fy : C(Z, Sph (k + 1))) (fF : Z →
    EuclideanSpace ℝ (Fin (k + 1))) (hfF : Continuous fF) (hsph : ∀ z, ‖initV (fy z).1 - w₀‖ = r →
    δ ≤ ‖fF z‖) : C(Z, Sph (k + 1)) :=
  ⟨fun z => if max ((fy z).1 (.last (k + 1))) (‖initV (fy z).1 - w₀‖ - r) ≤ 0
      then radFold hδ (fF z) else nPole (k + 1),
    Continuous.if_le (cont_radFoldSph continuous_const (fun _ => hδ) hfF) continuous_const
      ((by fun_prop : Continuous fun z => (fy z).1 _).max
        ((((cInitVec _).comp (continuous_subtype_val.comp fy.2)).sub continuous_const).norm.sub
          continuous_const)) continuous_const fun z hz =>
      radFold_ge hδ <| hsph z <|
        ((max_choice _ _).imp (·.symm.trans hz) (·.symm.trans hz)).elim (fun h0 => by
          have hs := h0 ▸ initV_sph (fy z)
          linarith [(le_max_right _ _).trans hz.le, norm_sub_norm_le (initV (fy z).1) w₀,
            show ‖initV (fy z).1‖ = 1 by nlinarith [norm_nonneg (initV (fy z).1)]])
          fun hr0 => by linarith⟩
private def pad0 {k : ℕ} (z : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k + 1)) :=
    eMk (Fin.lastCases 0 (z ·))
private lemma norm_pad0 {k : ℕ} (z : EuclideanSpace ℝ (Fin k)) : ‖pad0 z‖ = ‖z‖ := by
  nlinarith [norm_nonneg (pad0 z), norm_nonneg z, show ‖pad0 z‖ ^ 2 = ‖z‖ ^ 2 by
    rw [euc_sq, euc_sq, Fin.sum_univ_castSucc]; simp [pad0]]
private def liftLast {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) (hf :
    Continuous f) : C(EuclideanSpace ℝ (Fin (k + 1)), EuclideanSpace ℝ (Fin (k + 1))) :=
  ⟨fun v => eMk (Fin.lastCases (v (.last k)) (f (initV v) ·)),
    cEucMk <| Fin.lastCases (by simp only [Fin.lastCases_last]; fun_prop) fun i => by
      simp only [Fin.lastCases_castSucc]
      exact (PiLp.continuous_apply 2 _ i).comp (hf.comp (cInitVec k))⟩
private def liftEqv {k : ℕ} (L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := liftLast L L.continuous, invFun := liftLast L.symm L.symm.continuous
      map_add' := fun a b => PiLp.ext <| Fin.lastCases (by simp [liftLast])
        fun _ => by simp [liftLast, show initV (a + b) = initV a + initV b from rfl]
      map_smul' := fun c a => PiLp.ext <| Fin.lastCases (by simp [liftLast])
        fun _ => by simp [liftLast, show initV (c • a) = c • initV a from rfl]
      left_inv := fun _ => PiLp.ext <| Fin.lastCases (by simp [liftLast])
        fun _ => by simp [liftLast, initV]
      right_inv := fun _ => PiLp.ext <| Fin.lastCases (by simp [liftLast])
        fun _ => by simp [liftLast, initV] }
private lemma odd_cutFold {m : ℕ} {δ r c : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hc0 : 0 < c) (hδc : δ
    ≤ c * r) (Gh : C(EuclideanSpace ℝ (Fin (2 * m + 2)), EuclideanSpace ℝ (Fin (2 * m + 2)))) (z :
    EuclideanSpace ℝ (Fin (2 * m + 1))) (hrz1 : ‖z‖ + r < 1) (L : EuclideanSpace ℝ (Fin (2 * m + 1))
    ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * m + 1))) (hbd : ∀ u, ‖u‖ ≤ r → ∀ s ∈ Icc (0 : ℝ) 1,
      c * ‖u‖ ≤ ‖(1 - s) • Gh (pad0 z + u) + s • liftEqv L u‖) :
    ∀ (hrz : ‖pad0 z‖ + r < 1) (hcut : ∀ y : Sph (2 * m + 2),
      ‖initV y.1 - pad0 z‖ = r → δ ≤ ‖Gh (initV y.1)‖),
      Odd (kDeg (Nat.le_add_left 1 m) (cutFold hδ (pad0 z) hrz (.id _)
        (fun y => Gh (initV y.1)) (Gh.2.comp ((cInitVec _).comp continuous_subtype_val))
        hcut)) := fun hrz _ => by
  set w₀ := pad0 z; have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
  let L1 := liftEqv L; let L1c : C(_, _) := ⟨L1, L1.continuous⟩
  have hlo (u) : c * ‖u‖ ≤ ‖L1 u‖ := by
    by_cases hu : u = 0; · simp [hu]
    have hcp : 0 < r / ‖u‖ := div_pos hr (norm_pos_iff.mpr hu)
    have hb := hbd ((r / ‖u‖) • u)
      (by simp [norm_smul, abs_of_pos hr, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)])
      1 ⟨zero_le_one, le_rfl⟩
    simp only [sub_self, zero_smul, one_smul, zero_add, map_smul, norm_smul, norm_eq_abs,
      abs_of_pos hcp] at hb
    exact le_of_mul_le_mul_left (by linarith) hcp
  have hsbd (s : I) (v) (hv : ‖v‖ = 1) : δ ≤ ‖L1 (v - (1 - s.1) • w₀)‖ :=
    hδc.trans <| (mul_le_mul_of_nonneg_left (by
      have h1 := norm_sub_norm_le v ((1 - s.1) • w₀)
      rw [hv, norm_smul, norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr s.2.2), norm_pad0]
        at h1
      linarith [hrz1, mul_le_of_le_one_left (norm_nonneg z) (by linarith [s.2.1] : 1 - s.1 ≤ 1)])
      hc0.le).trans (hlo _)
  have hLbd v (hv : ‖v‖ = 1) : δ ≤ ‖L1c v‖ := by simpa [L1c] using hsbd 1 v hv
  let Ψ := hFold hδ ⟨fun v => L1 (v - w₀), L1.continuous.comp (by fun_prop)⟩
    fun v hv => by simpa using hsbd 0 v hv
  have hiv : Continuous fun p : Sph (2 * m + 2) × I => initV p.1.1 :=
    (cInitVec _).comp (continuous_subtype_val.comp continuous_fst)
  suffices Odd (kDeg hm1 Ψ) from (congr_arg Odd (kDeg_hom hm1 (cutFold hδ w₀
    hrz pFst
      (fun p => (1 - p.2.1) • Gh (initV p.1.1) + p.2.1 • L1 (initV p.1.1 - w₀)) (by fun_prop)
      fun p he => hδc.trans <| by
        have h := hbd (initV p.1.1 - w₀) he.le p.2.1 p.2.2
        change ‖initV p.1.1 - w₀‖ = r at he; rwa [add_sub_cancel, he] at h)
    (fun y => by
      change (if max (y.1 (.last _)) (‖initV y.1 - w₀‖ - r) ≤ 0 then _ else _) =
        if max (y.1 (.last _)) (‖initV y.1 - w₀‖ - r) ≤ 0 then _ else _
      split_ifs <;> simp)
    fun y => by
      change (if max (y.1 (.last _)) (‖initV y.1 - w₀‖ - r) ≤ 0 then _ else _) =
        if y.1 (.last _) ≤ 0 then radFold hδ (L1 (initV y.1 - w₀)) else _
      simp only [max_le_iff, sub_nonpos, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
      split_ifs with h1 h2 h2
      exacts [rfl, (h2 h1.1).elim, (radFold_ge hδ (hδc.trans ((mul_le_mul_of_nonneg_left
        (not_le.mp fun b => h1 ⟨h2, b⟩).le hc0.le).trans (hlo _)))).symm, rfl])).mpr this
  have h2 : kDeg hm1 Ψ = kDeg hm1 (hFold hδ L1c hLbd) := kDeg_hom hm1
    (hGlue pFst (fun _ => δ) continuous_const (fun _ => hδ)
      (fun p => L1 (initV p.1.1 - (1 - p.2.1) • w₀)) (by fun_prop) fun p => hsbd p.2 _)
    (fun y => by change (if y.1 (.last _) ≤ 0 then _ else _) = if y.1 (.last _) ≤ 0 then _ else _
                 split_ifs <;> simp)
    fun y => by change (if y.1 (.last _) ≤ 0 then _ else _) = if y.1 (.last _) ≤ 0 then _ else _
                split_ifs <;> simp [L1c]
  have hnz (E : EuclideanSpace ℝ (Fin (2 * m + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * m + 2)))
      (u : Sph (2 * m + 1)) : E u.1 ≠ 0 := fun e =>
    E.injective.ne (fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp u.2)
      (e.trans E.map_zero.symm)
  obtain ⟨H3, h30, h31⟩ := hFold_susp hδ L1c L1.map_zero (hnz L1) (fun t _ u _ =>
    L1.map_smul t u) hLbd
  rw [h2, kDeg_hom hm1 H3 h30 h31]; let g₁ := unitSph L1c (hnz L1)
  let g₂ := unitSph ⟨L1.symm, L1.symm.continuous⟩ (hnz L1.symm)
  have hgi (u) : g₂ (g₁ u) = u := Subtype.ext <| by
    change ‖L1.symm (‖L1 u.1‖⁻¹ • L1 u.1)‖⁻¹ • L1.symm (‖L1 u.1‖⁻¹ • L1 u.1) = u.1
    rw [map_smul, L1.symm_apply_apply, norm_smul, norm_inv, norm_norm, mem_sphere_zero_iff_norm.mp
      u.2, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hnz L1 u)), one_smul]
  have hmul : kDeg hm1 (uSusp g₂) * kDeg hm1 (uSusp g₁) = 1 := by
    rw [← kDeg_comp hm1, show (uSusp g₂).comp (uSusp g₁) = .id _ from ext
      fun x => sExt <| Fin.lastCases
        ((freeSusp_last g₂ _).trans (freeSusp_last g₁ x)) fun i => by
          have hl := freeSusp_last g₁ x; set s := sqrt (1 - x.1 (.last _) ^ 2)
          dsimp only [comp_apply, id_apply]; rw [freeSusp_castSucc, hl]; by_cases hs : s = 0
          · have hsq : 1 - x.1 (.last _) ^ 2 = 0 := by
              rw [← sq_sqrt (sub_nonneg.mpr (sph_le1 x (.last _)))]
              exact (congr_arg (· ^ 2) hs).trans (by norm_num)
            have h0 : initV x.1 = 0 :=
              norm_eq_zero.mp (by nlinarith [initV_sph x, norm_nonneg (initV x.1)])
            rw [show sqrt (1 - x.1 (.last _) ^ 2) = 0 from hs, zero_mul]
            exact (congr_arg (· i) h0).symm
          · rw [show sSlice (uSusp g₁ x) = g₁ (sSlice x) from
              sExt fun _ => by simp [sSlice, hl, freeSusp_castSucc, show sqrt (1 -
                x.1 (.last _) ^ 2) = s from rfl, hs], hgi]
            simp [sSlice, show sqrt (1 - x.1 (.last _) ^ 2) = s from rfl, hs,
              mul_div_cancel₀ _ hs], kDeg_id hm1]
  exact (Int.eq_one_or_neg_one_of_mul_eq_one' hmul).elim (·.2 ▸ odd_one) (·.2 ▸ ⟨-1, by ring⟩)
private lemma initV_le {k : ℕ} (v : EuclideanSpace ℝ (Fin (k + 1))) : ‖initV v‖ ≤ ‖v‖ := by
  have h2 := euc_sq v; rw [Fin.sum_univ_castSucc] at h2
  have hi : ‖initV v‖ ^ 2 = ∑ i : Fin k, v i.castSucc ^ 2 := euc_sq _
  nlinarith [norm_nonneg (initV v), norm_nonneg v, sq_nonneg (v (.last k))]
private lemma liftLast_loc {n : ℕ} (G : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) (hz1 : ‖z‖ < 1)
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hLd : ∀ c > 0, ∃ r > 0, ∀ u, ‖u‖ < r → ‖G (z + u) - L u‖ ≤ c * ‖u‖) :
    ∃ r > 0, ∃ c > 0, r < 1 - ‖z‖ ∧ ∀ u, ‖u‖ ≤ r → ∀ s ∈ Icc (0 : ℝ) 1,
      c * ‖u‖ ≤ ‖(1 - s) • liftLast G G.2 (pad0 z + u) + s • liftEqv L u‖ := by
  let Gh := liftLast G G.2; let L1 := liftEqv L
  let cz : ℝ := (2 * (‖L1.symm.toContinuousLinearMap‖ + 1))⁻¹
  have hcz : 0 < cz := by positivity
  have hlo u : 2 * cz * ‖u‖ ≤ ‖L1 u‖ := by
    have := L1.symm.toContinuousLinearMap.le_opNorm (L1 u)
    rw [show L1.symm.toContinuousLinearMap (L1 u) = u from L1.symm_apply_apply u] at this
    dsimp only [cz]; rw [mul_comm 2, mul_assoc]
    refine (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < _)).mpr ?_
    nlinarith [norm_nonneg (L1 u)]
  obtain ⟨r0, hr0, hdf⟩ := hLd cz hcz
  refine ⟨min (r0 / 2) ((1 - ‖z‖) / 2), lt_min (half_pos hr0) (by linarith), cz, hcz,
    (min_le_right ..).trans_lt (by linarith), fun u hu s hs => ?_⟩
  have hge : Gh (pad0 z + u) - L1 u = pad0 (G (z + initV u) - L (initV u)) :=
    PiLp.ext <| Fin.lastCases (by simp [Gh, L1, liftEqv, liftLast, pad0, eMk])
      fun i => by
        have hi : initV (pad0 z + u) = z + initV u :=
          PiLp.ext fun _ => by simp [initV, pad0, eMk]
        simp [Gh, L1, liftEqv, liftLast, hi]; simp [pad0, eMk]
  have hrem : ‖Gh (pad0 z + u) - L1 u‖ ≤ cz * ‖u‖ := by
    rw [hge, norm_pad0]
    exact (hdf _ (((initV_le u).trans hu).trans_lt
      ((min_le_left ..).trans_lt (half_lt_self hr0)))).trans
      (mul_le_mul_of_nonneg_left (initV_le u) hcz.le)
  have h1 := norm_sub_norm_le (L1 u) (-((1 - s) • (Gh (pad0 z + u) - L1 u)))
  rw [sub_neg_eq_add, show L1 u + (1 - s) • (Gh (pad0 z + u) - L1 u) =
    (1 - s) • Gh (pad0 z + u) + s • L1 u by ext; simp; ring, norm_neg, norm_smul,
    norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2)] at h1
  linarith [hlo u,
    (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1] : 1 - s ≤ 1)).trans hrem]
private lemma hFold_kDeg {m : ℕ} (hm : 1 ≤ m) (h : C(Sph (2 * m), Sph (2 * m)))
    (G : C(EuclideanSpace ℝ (Fin (2 * m + 1)), EuclideanSpace ℝ (Fin (2 * m + 1))))
    (hGh : ∀ x : Sph (2 * m), ‖G x.1 - (h x).1‖ < 1 / 2)
    (hGhnz : ∀ u : Sph (2 * m + 1), liftLast G G.2 u.1 ≠ 0) {δ c₀ : ℝ} (hδ : 0 < δ)
    (hδc : δ ≤ c₀) (hbd : ∀ v, ‖v‖ = 1 → c₀ ≤ ‖liftLast G G.2 v‖) :
    kDeg (Nat.le_add_left 1 m) (hFold hδ (liftLast G G.2) fun v hv =>
      hδc.trans (hbd v hv)) = kDeg hm h := by
  have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m; let Gh := liftLast G G.2
  have hc0 : 0 < c₀ := hδ.trans_le hδc
  let Ghom : C(EuclideanSpace ℝ (Fin (2 * m + 2)), EuclideanSpace ℝ (Fin (2 * m + 2))) :=
    ⟨fun v => if v = 0 then 0 else ‖v‖ • Gh (‖v‖⁻¹ • v),
      (cont_homogExt (X := Unit) (g := fun p => Gh p.2.1) (by fun_prop)).comp
        ((continuous_const (y := ())).prodMk continuous_id)⟩
  have hG1 v (hv : ‖v‖ = 1) : Ghom v = Gh v := by
    change (if v = 0 then 0 else _) = _; rw [if_neg (by rintro rfl; simp at hv), hv]; simp
  have hG1nz (u : Sph (2 * m + 1)) : Ghom u.1 ≠ 0 :=
    (hG1 u.1 (norm_eq_of_mem_sphere u)).symm ▸ hGhnz u
  have hiv : Continuous fun p : Sph (2 * m + 2) × I => initV p.1.1 :=
    (cInitVec _).comp (continuous_subtype_val.comp continuous_fst)
  have h12 := kDeg_hom hm1 (hGlue (Z := Sph (2 * m + 2) × I) pFst
    (fun p => (1 - p.2.1) * δ + p.2.1 * c₀) (by fun_prop)
    (fun p => by nlinarith [p.2.2.1, p.2.2.2, hδc])
    (fun p => (1 - p.2.1) • Gh (initV p.1.1) + p.2.1 • Ghom (initV p.1.1)) (by fun_prop)
    fun p (hp : ‖initV p.1.1‖ = 1) => by
      rw [hG1 _ hp, ← add_smul, sub_add_cancel, one_smul]
      exact (by nlinarith [p.2.2.1, p.2.2.2, hδc] : _ ≤ c₀).trans (hbd _ hp))
    (f := hFold hδ Gh fun v hv => hδc.trans (hbd v hv))
    (fun x => by
      change (if x.1 (.last _) ≤ 0 then _ else _) = if x.1 (.last _) ≤ 0 then _ else _
      split_ifs <;> simp [radFold])
    (g := hFold hc0 Ghom fun v hv => (hG1 v hv).symm ▸ hbd v hv)
    (fun x => by
      change (if x.1 (.last _) ≤ 0 then _ else _) = if x.1 (.last _) ≤ 0 then _ else _
      split_ifs <;> simp [radFold])
  obtain ⟨H3, h30, h31⟩ := hFold_susp hc0 Ghom (if_pos rfl) hG1nz
    (fun s hs u hu => by
      change (if s • u = 0 then 0 else _) = _
      rw [if_neg (smul_ne_zero hs.ne' (by rintro rfl; simp at hu)), hG1 u hu, norm_smul,
        norm_of_nonneg hs.le, hu, mul_one, smul_smul, inv_mul_cancel₀ hs.ne', one_smul])
    fun v hv => (hG1 v hv).symm ▸ hbd v hv
  obtain ⟨Hg, hg0, hg1⟩ := sph_geo_hom (f := unitSph Ghom hG1nz)
    (g := uSusp h) fun u hu => by
      have hg : (unitSph Ghom hG1nz u).1 = ‖Gh u.1‖⁻¹ • Gh u.1 := by
        simp [unitSph, hG1 u.1 (norm_eq_of_mem_sphere u)]
      have hl0 : u.1 (.last (2 * m + 1)) = 0 := by
        have := congr_arg (· (.last (2 * m + 1))) hu
        have hgl : (Gh u.1) (.last (2 * m + 1)) = u.1 (.last (2 * m + 1)) := by
          simp [Gh, liftLast, eMk]
        simp only [PiLp.add_apply, PiLp.zero_apply, hg, PiLp.smul_apply, smul_eq_mul, hgl,
          freeSusp_last] at this
        nlinarith [show 0 < ‖Gh u.1‖⁻¹ from inv_pos.mpr (norm_pos_iff.mpr (hGhnz u))]
      let x := sSlice u
      have hgx : G x.1 = -(‖Gh u.1‖ • (h x).1) := by
        have hn0 : ‖Gh u.1‖ ≠ 0 := norm_ne_zero_iff.mpr (hGhnz u)
        simpa only [smul_smul, mul_inv_cancel₀ hn0, one_smul, smul_neg] using
          congr_arg (‖Gh u.1‖ • ·) (eq_neg_of_add_eq_zero_left (PiLp.ext fun i => by
            simpa [hg, Gh, liftLast, show initV u.1 = x.1 from
              PiLp.ext fun _ => by simp [initV, x, sSlice, hl0],
              freeSusp_castSucc, x, hl0] using congr_arg (· i.castSucc) hu :
            ‖Gh u.1‖⁻¹ • G x.1 + (h x).1 = 0))
      have hn1 : ‖G x.1 - (h x).1‖ = ‖Gh u.1‖ + 1 := by
        rw [hgx, show -(‖Gh u.1‖ • (h x).1) - (h x).1 = (-(‖Gh u.1‖ + 1)) • (h x).1 by
          ext; simp; ring, norm_smul, norm_eq_abs,
          abs_of_neg (by linarith [norm_nonneg (Gh u.1)]), neg_neg, norm_eq_of_mem_sphere,
          mul_one]
      linarith [hGh x, norm_nonneg (Gh u.1)]
  obtain ⟨H4, h40, h41⟩ := freeSusp_hom Hg hg0 hg1
  rw [h12, kDeg_hom hm1 H3 h30 h31, kDeg_hom hm1 H4 h40 h41,
    kDeg_freeSusp_sq hm h]
private lemma odd_zero_finset {n : ℕ} (G : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    (hGodd : ∀ v, G (-v) = -G v) (hisol : ∀ z, ‖z‖ ≤ 1 → G z = 0 → ∃ r > 0, ∃ c > 0,
      ∀ u, ‖u‖ ≤ r → c * ‖u‖ ≤ ‖liftLast G G.2 (pad0 z + u)‖) :
    ∃ Z : Finset (EuclideanSpace ℝ (Fin n)), (∀ z, z ∈ Z ↔ ‖z‖ ≤ 1 ∧ G z = 0) ∧ Odd Z.card := by
  classical
  let Gh := liftLast G G.2
  have hZf : {z : EuclideanSpace ℝ (Fin n) | ‖z‖ ≤ 1 ∧ G z = 0}.Finite :=
    ((isCompact_closedBall 0 1).of_isClosed_subset ((isClosed_le continuous_norm
      continuous_const).inter (isClosed_eq G.2 continuous_const)) fun _ h =>
      mem_closedBall_zero_iff.mpr h.1).finite
      ⟨discreteTopology_iff_isOpen_singleton.mpr fun ⟨z, hz⟩ => by
        obtain ⟨rz, hrz, cz, hcz, hbd⟩ := hisol z hz.1 hz.2
        refine isOpen_induced_iff.mpr ⟨ball z rz, isOpen_ball, Set.ext fun ⟨w, hw⟩ =>
          ⟨fun hd => Subtype.ext <| sub_eq_zero.mp <| norm_eq_zero.mp <| le_antisymm
            (nonpos_of_mul_nonpos_right ?_ hcz) (norm_nonneg _),
           fun e => by cases e; simpa using hrz⟩⟩
        have hb := hbd (pad0 (w - z))
          ((norm_pad0 _).trans_le (by simpa [dist_eq_norm] using hd.le))
        have h0 : Gh (pad0 z + pad0 (w - z)) = 0 := PiLp.ext <| Fin.lastCases
          (by simp [Gh, liftLast, pad0, eMk]) fun i => by
            have hi : initV (pad0 z + pad0 (w - z)) = w :=
              PiLp.ext fun _ => by simp [initV, pad0, eMk]
            simp only [Gh, liftLast, coe_mk, eMk, Fin.lastCases_castSucc, hi]
            have hw0 : G w = 0 := hw.2; rw [hw0]; rfl
        rw [show liftLast G G.2 _ = 0 from h0, norm_zero, norm_pad0] at hb; exact hb⟩
  have h0Z : (0 : EuclideanSpace ℝ (Fin n)) ∈ hZf.toFinset := hZf.mem_toFinset.mpr ⟨by simp,
    PiLp.ext fun i => by
      have : (G 0).ofLp i = -(G 0).ofLp i := by simpa using congr_arg (·.ofLp i) (hGodd 0)
      change (G 0).ofLp i = 0; linarith⟩
  have hev : ∀ (k : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))), S.card = k →
      (∀ z ∈ S, -z ≠ z ∧ -z ∈ S) → Even S.card := fun k => Nat.strongRecOn k fun _ ih S _ hS =>
    S.eq_empty_or_nonempty.elim (· ▸ .zero) fun ⟨z, hz⟩ => by
      have c1 := card_erase_add_one hz; have c2 := card_erase_add_one (mem_erase.mpr (hS z hz))
      rw [← c1, ← c2, add_assoc]; refine (ih _ (by omega) _ rfl fun w hw => ?_).add ⟨1, rfl⟩
      obtain ⟨h1, hw'⟩ := mem_erase.mp hw; obtain ⟨h2, h3⟩ := mem_erase.mp hw'
      exact ⟨(hS w h3).1, mem_erase.mpr ⟨fun e => h2 (neg_inj.mp e),
        mem_erase.mpr ⟨fun e => h1 (neg_eq_iff_eq_neg.mp e), (hS w h3).2⟩⟩⟩
  refine ⟨hZf.toFinset, fun _ => hZf.mem_toFinset, card_erase_add_one h0Z ▸
    (hev _ _ rfl fun z hz => ?_).add_one⟩
  obtain ⟨h0, h1, h2⟩ := (mem_erase.mp hz).imp_right hZf.mem_toFinset.mp
  exact ⟨fun e => h0 (PiLp.ext fun i => by have := congr_arg (· i) e; simp at *; linarith),
    mem_erase.mpr ⟨neg_ne_zero.mpr h0, hZf.mem_toFinset.mpr ⟨by simpa, by simp [hGodd, h2]⟩⟩⟩
private lemma cutFold_sum_kDeg {m : ℕ} {Z : Finset (EuclideanSpace ℝ (Fin (2 * m + 1)))}
    {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hsep : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → r ≤ ‖a - b‖ / 3)
    (Gh : C(EuclideanSpace ℝ (Fin (2 * m + 2)), EuclideanSpace ℝ (Fin (2 * m + 2))))
    (hbd : ∀ v, ‖v‖ = 1 → δ ≤ ‖Gh v‖)
    (hout : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1 \
      ⋃ z : Z, ball (pad0 z.1) r, δ ≤ ‖Gh v‖)
    (Φz : Z → C(Sph (2 * m + 2), Sph (2 * m + 2)))
    (hΦ : ∀ z : Z, ∃ hrz, ∃ hcut, Φz z = cutFold (r := r) hδ (pad0 z.1) hrz (.id _)
      (fun y => Gh (initV y.1)) (Gh.2.comp ((cInitVec _).comp continuous_subtype_val)) hcut) :
    kDeg (Nat.le_add_left 1 m) (hFold hδ Gh hbd) =
      ∑ z : Z, kDeg (Nat.le_add_left 1 m) (Φz z) := by
  classical
  have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : C(Sph (2 * m + 2), Sph (2 * m + 2)), Ψ = hFold hδ Gh hbd := ⟨_, rfl⟩
  have hk := kMap_wedge_sum hm1 (nPole _) univ Φz Ψ
    (fun a _ b _ hab y => by
      obtain ⟨_, _, ea⟩ := hΦ a; obtain ⟨_, _, eb⟩ := hΦ b; rw [ea, eb]
      by_cases ha : max (y.1 (.last _)) (‖initV y.1 - pad0 a.1‖ - r) ≤ 0; swap
      · exact .inl (if_neg ha)
      refine .inr (if_neg fun hb => ?_); simp only [max_le_iff, sub_nonpos, id_apply] at ha hb
      have htr := norm_add_le (pad0 a.1 - initV y.1) (initV y.1 - pad0 b.1)
      rw [sub_add_sub_cancel, show pad0 a.1 - pad0 b.1 = pad0 (a.1 - b.1) from
        PiLp.ext (Fin.lastCases (by simp [pad0]) fun _ => by simp [pad0]), norm_pad0,
        norm_sub_rev (pad0 a.1)] at htr
      linarith [ha.2, hb.2, hr, hsep a.1 a.2 b.1 b.2 (Subtype.val_injective.ne hab)])
    (fun y hall => by
      rw [hΨ]; change (if y.1 (.last _) ≤ 0 then _ else _) = _; split_ifs with hle; swap; · rfl
      by_cases hex : ∃ z : Z, ‖initV y.1 - pad0 z.1‖ < r
      · obtain ⟨z, hz⟩ := hex; obtain ⟨_, _, ez⟩ := hΦ z
        simpa [ez, cutFold, max_le_iff, hle, hz.le] using hall z (mem_univ z)
      · exact radFold_ge hδ <| hout _ ⟨mem_closedBall_zero_iff.mpr (by
          nlinarith [initV_sph y, norm_nonneg (initV y.1), sq_nonneg (y.1 (.last _))]),
          by simpa [dist_eq_norm, not_exists, not_lt] using hex⟩)
    fun z _ y hne => by
      obtain ⟨_, _, ez⟩ := hΦ z; rw [ez] at hne ⊢; rw [hΨ]
      have h1 := not_not.mp fun h => hne (if_neg h)
      change (if _ ≤ 0 then _ else _) = if _ ≤ 0 then _ else _
      rw [if_pos (max_le_iff.mp h1).1, if_pos h1]
  simp_rw [kDeg_spec hm1, ← sum_smul] at hk; rw [← hΨ]
  exact sub_eq_zero.mp (zsmul_bottGen_zero (by rw [sub_smul, hk, sub_self]))
private lemma odd_kDeg_of_odd {m : ℕ} (hm : 1 ≤ m) (h : C(Sph (2 * m), Sph (2 * m)))
    (hodd : ∀ x, h (negSph (2 * m) x) = negSph (2 * m) (h x)) : Odd (kDeg hm h) := by
  classical
  let n := 2 * m + 1; have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
  obtain ⟨G, hGodd, hGh, hGreg⟩ := ex_odd_reg h hodd
  have hGs (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) : 1 / 2 < ‖G x‖ := by
    let xs : Sph (2 * m) := ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩
    have := norm_sub_norm_le (h xs).1 (G xs.1)
    rw [norm_eq_of_mem_sphere, norm_sub_rev] at this; linarith [hGh xs]
  let Gh := liftLast G G.2
  have hloc (z : EuclideanSpace ℝ (Fin n)) (hz1 : ‖z‖ ≤ 1) (hGz : G z = 0) :
      ∃ (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (rz cz : ℝ), 0 < rz ∧
        0 < cz ∧ ‖z‖ + rz < 1 ∧ ∀ u, ‖u‖ ≤ rz → ∀ s ∈ Icc (0 : ℝ) 1,
          cz * ‖u‖ ≤ ‖(1 - s) • Gh (pad0 z + u) + s • liftEqv L u‖ := by
    have hn1 : ‖z‖ ≠ 1 := fun e => by linarith [hGs z e, show ‖G z‖ = 0 by simp [hGz]]
    obtain ⟨L, hLd⟩ := hGreg z hz1 hGz
    obtain ⟨r, hr, cz, hcz, hr1, hb⟩ := liftLast_loc G z (lt_of_le_of_ne hz1 hn1) L hLd
    exact ⟨L, r, cz, hr, hcz, by linarith, hb⟩
  obtain ⟨Z, hZmem, hZodd⟩ := odd_zero_finset G hGodd fun z hz1 hz0 =>
    let ⟨_, rz, cz, hrz, hcz, _, hb⟩ := hloc z hz1 hz0
    ⟨rz, hrz, cz, hcz, fun u hu => by simpa using hb u hu 0 ⟨le_rfl, zero_le_one⟩⟩
  have hGh0 {v} (hv : ‖v‖ ≤ 1) (h0 : Gh v = 0) : v = pad0 (initV v) ∧ initV v ∈ Z :=
    ⟨PiLp.ext <| Fin.lastCases (by
        simpa [Gh, liftLast, pad0, eMk, n] using congr_arg (· (.last n)) h0)
        fun _ => by simp [pad0, initV, eMk],
     (hZmem _).mpr ⟨(initV_le v).trans hv, PiLp.ext fun i => by
       simpa [Gh, liftLast] using congr_arg (· i.castSucc) h0⟩⟩
  have hGhnz (u : Sph n) : Gh u.1 ≠ 0 := fun hu => by
    have h1 := norm_eq_of_mem_sphere u; obtain ⟨he, hm'⟩ := hGh0 h1.le hu
    linarith [hGs _ (by rwa [← norm_pad0, ← he]),
      show ‖G (initV u.1)‖ = 0 by simp [((hZmem _).mp hm').2]]
  obtain ⟨u0, _, hu0⟩ := isCompact_univ.exists_isMinOn ⟨sBase n, trivial⟩
    (f := fun u : Sph n => ‖Gh u.1‖) (Gh.2.comp continuous_subtype_val).norm.continuousOn
  have hGh_bd v (hv : ‖v‖ = 1) : ‖Gh u0.1‖ ≤ ‖Gh v‖ :=
    let u : Sph n := ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩; @hu0 u trivial
  choose LZ rz cz hrz hcz hrz1 hZbd using fun z : Z =>
    hloc z.1 ((hZmem _).mp z.2).1 ((hZmem _).mp z.2).2
  have hZne : (Finset.univ : Finset Z).Nonempty := ⟨⟨0, (hZmem 0).mpr ⟨by simp, PiLp.ext fun i => by
      have := congr_arg (·.ofLp i) (hGodd 0); simp at this
      change (G 0).ofLp i = 0; linarith⟩⟩, Finset.mem_univ _⟩
  obtain ⟨r, hr, hr_le, hr_sep⟩ : ∃ r > 0, (∀ z, r ≤ rz z) ∧
      ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → r ≤ ‖a - b‖ / 3 := by
    let rs : ℝ := if h2 : Z.offDiag.Nonempty then Z.offDiag.inf' h2 fun p => ‖p.1 - p.2‖ / 3 else 1
    refine ⟨min (Finset.univ.inf' hZne rz) rs, lt_min ((lt_inf'_iff hZne).mpr fun z _ => hrz z) ?_,
      fun z => (min_le_left ..).trans (inf'_le rz (Finset.mem_univ z)),
      fun a ha b hb hab => (min_le_right ..).trans ?_⟩
    · dsimp only [rs]; split_ifs with h2
      exacts [(lt_inf'_iff h2).mpr fun _ hp =>
        div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (mem_offDiag.mp hp).2.2)) (by norm_num), one_pos]
    · have hm' : (a, b) ∈ Z.offDiag := mem_offDiag.mpr ⟨ha, hb, hab⟩
      dsimp only [rs]; rw [dif_pos ⟨_, hm'⟩]; exact inf'_le (fun p => ‖p.1 - p.2‖ / 3) hm'
  obtain ⟨δ1, hδ1, hδ1u, hδ1c⟩ : ∃ δ1 > 0, δ1 ≤ ‖Gh u0.1‖ ∧ ∀ z, δ1 ≤ cz z * r :=
    ⟨min ‖Gh u0.1‖ (Finset.univ.inf' hZne cz * r), lt_min (norm_pos_iff.mpr (hGhnz u0))
      (mul_pos ((lt_inf'_iff hZne).mpr fun z _ => hcz z) hr), min_le_left ..,
      fun z => (min_le_right ..).trans
        (mul_le_mul_of_nonneg_right (inf'_le cz (Finset.mem_univ z)) hr.le)⟩
  let Kout : Set (EuclideanSpace ℝ (Fin (n + 1))) := closedBall 0 1 \ ⋃ z : Z, ball (pad0 z.1) r
  obtain ⟨δ, hδ, hδ1', hδout⟩ : ∃ δ > 0, δ ≤ δ1 ∧ ∀ v ∈ Kout, δ ≤ ‖Gh v‖ := by
    rcases Kout.eq_empty_or_nonempty with he | hne
    · exact ⟨δ1, hδ1, le_rfl, fun _ hv => (he ▸ hv).elim⟩
    obtain ⟨v, hv, hm'⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).diff
      (isOpen_iUnion fun _ => isOpen_ball)).exists_isMinOn hne Gh.2.norm.continuousOn
    refine ⟨min δ1 ‖Gh v‖, lt_min hδ1 (norm_pos_iff.mpr fun h0 => hv.2 (mem_iUnion.mpr ?_)),
      min_le_left .., fun _ hw => (min_le_right ..).trans (hm' hw)⟩
    obtain ⟨he, hz⟩ := hGh0 (mem_closedBall_zero_iff.mp hv.1) h0
    exact ⟨⟨_, hz⟩, mem_ball.mpr (by rw [dist_eq_norm, ← he, sub_self, norm_zero]; exact hr)⟩
  have hδc : δ ≤ ‖Gh u0.1‖ := hδ1'.trans hδ1u
  have hδcz (z : Z) : δ ≤ cz z * r := hδ1'.trans (hδ1c z)
  have hrz' (z : Z) : ‖pad0 z.1‖ + r < 1 := by rw [norm_pad0]; linarith [hrz1 z, hr_le z]
  have hcut' (z : Z) (y : Sph (2 * m + 2)) (he : ‖initV y.1 - pad0 z.1‖ = r) :
      δ ≤ ‖Gh (initV y.1)‖ := (hδcz z).trans <| by
    have hb := hZbd z (initV y.1 - pad0 z.1) (he.le.trans (hr_le z)) 0 ⟨le_rfl, zero_le_one⟩
    rwa [sub_zero, one_smul, zero_smul, add_zero, add_sub_cancel, he] at hb
  obtain ⟨Φz, hΦz⟩ : ∃ Φz : Z → C(Sph (2 * m + 2), Sph (2 * m + 2)), ∀ z, Φz z =
      cutFold (r := r) hδ (pad0 z.1) (hrz' z) (.id _) (fun y => Gh (initV y.1))
        (Gh.2.comp ((cInitVec (2 * m + 2)).comp continuous_subtype_val)) (hcut' z) :=
    ⟨_, fun _ => rfl⟩
  have hsum : kDeg hm h = ∑ z : Z, kDeg hm1 (Φz z) :=
    (hFold_kDeg hm h G hGh hGhnz hδ hδc hGh_bd).symm.trans <|
      cutFold_sum_kDeg hδ hr hr_sep Gh (fun v hv => hδc.trans (hGh_bd v hv)) hδout Φz
        fun z => ⟨hrz' z, hcut' z, hΦz z⟩
  have hod (z : Z) : kDeg hm1 (Φz z) % 2 = 1 := Int.odd_iff.mp <| (hΦz z).symm ▸
    odd_cutFold hδ hr (hcz z) (hδcz z) Gh z.1 (by linarith [hrz1 z, hr_le z]) (LZ z)
      (fun u hu => hZbd z u (hu.trans (hr_le z))) (hrz' z) (hcut' z)
  rw [hsum, Int.odd_iff, sum_int_mod, sum_congr rfl fun z _ => hod z, sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul, mul_one]
  have hZo := Nat.odd_iff.mp hZodd; omega
private lemma odd_kDeg_suspOdd {m : ℕ} (hm : 1 ≤ m) (f : C(Sph (2 * m - 1), Sph (2 * m -
    1))) (hodd : ∀ x, f (negSph (2 * m - 1) x) = negSph (2 * m - 1) (f x)) : Odd (kDeg hm (oSusp
    hm f)) :=
  odd_kDeg_of_odd hm (oSusp hm f) fun x => by
    have hus (y) : uSusp f (negSph _ y) = negSph _ (uSusp f y) :=
      sExt <| Fin.lastCases (by simp [uSusp, sFam, negSph]) fun i => by
        have hl : (negSph _ y).1 (.last _) = -y.1 (.last _) := rfl
        change (uSusp f _).1 i.castSucc = -(uSusp f y).1 i.castSucc
        simp only [freeSusp_castSucc, hl, neg_sq]; set r := sqrt (1 - y.1 (.last _) ^ 2)
        by_cases hr : r = 0; · simp [hr]
        have hsr : sqrt (1 - (negSph _ y).1 (.last _) ^ 2) = r := by simp [hl, r]
        have hne : sSlice (negSph _ y) = negSph _ (sSlice y) := by
          simp only [sSlice, hsr, show sqrt (1 - y.1 (.last _) ^ 2) = r from rfl,
            dif_neg hr]
          exact sExt fun _ => by simp [negSph, neg_div]
        rw [hne, hodd]; simp [negSph]
    dsimp only [oSusp, comp_apply]
    rw [show sCast (by omega : 2 * m = 2 * m - 1 + 1) (negSph _ x) =
      negSph _ (sCast (by omega) x) from sExt fun _ => rfl, hus]; exact sExt fun _ => rfl
private lemma borsuk_lt {n k : ℕ} (hk : k < n) (g : C(Sph n, Sph k)) (hodd : ∀ x, g (negSph n
    x) = negSph k (g x)) : False := by
  let fv (y : Sph k) (i : Fin (n + 1)) : ℝ := if h : i.1 < k + 1 then y.1 ⟨i.1, h⟩ else 0
  let G : C(Sph n, Sph n) := (⟨fun y => sMk (fv y) (by
      let emb := Fin.castLE (by omega : k + 1 ≤ n + 1)
      rw [← sum_subset (subset_univ (univ.image emb)) fun i _ hi => by
            dsimp only [fv]; rw [dif_neg fun h => hi (mem_image.mpr ⟨⟨i.1, h⟩, mem_univ _, rfl⟩)]
            exact zero_pow two_ne_zero, sum_image (Fin.castLE_injective _).injOn]
      exact (sum_congr rfl fun j _ => by
        have hj : (emb j).1 < k + 1 := j.2
        dsimp only [fv]; rw [dif_pos hj]; rfl).trans (sph_sq y)),
    (cEucMk fun i => by
      dsimp [fv]; split_ifs <;> fun_prop).subtype_mk _⟩ : C(Sph k, Sph n)).comp g
  have hGo x : G (negSph n x) = negSph n (G x) := sExt fun i => by
    change fv (g (negSph n x)) i = -fv (g x) i; rw [hodd]; dsimp [fv, negSph]; split_ifs <;> simp
  have hGl x : (G x).1 (.last n) = 0 := dif_neg (by simp; omega)
  have hzero {m} (hm : 1 ≤ m) (F : C(Sph (2 * m), Sph (2 * m))) (j0 : Fin (2 * m + 1))
      (h0 : ∀ x, (F x).1 j0 = 0) : ¬ Odd (kDeg hm F) := fun ho =>
    Int.not_even_iff_odd.mpr ho <| (zsmul_bottGen_zero <| (kDeg_spec hm F).symm.trans <|
      kMap_eq_zero_of_avoid (by omega) F (sMk (fun j => if j = j0 then 1 else 0) (by simp))
        (fun x e => by simpa [h0 x] using congr_arg (·.1 j0) e) (bGen_mem m)) ▸ .zero
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact hzero (by omega) G (.last _) hGl (odd_kDeg_of_odd (by omega) G hGo)
  · let f : C(Sph (2 * (m + 1) - 1), Sph (2 * (m + 1) - 1)) :=
      (sCast (by omega)).comp (G.comp (sCast (by omega)))
    refine hzero (Nat.le_add_left 1 m) (oSusp _ f) ⟨2 * m + 1, by omega⟩ (fun z => ?_)
      (odd_kDeg_suspOdd _ f fun x => sExt fun i =>
        congr_arg (fun w : Sph (2 * m + 1) => w.1 ⟨i.1, by omega⟩)
          ((show sCast (by omega) (negSph _ x) = negSph _ (sCast (by omega) x) from sExt fun
            _ => rfl) ▸ hGo _))
    change (uSusp f (sCast (by omega) z)).1 (⟨2 * m + 1, by omega⟩ : Fin _).castSucc = 0
    rw [freeSusp_castSucc, show (f _).1 ⟨2 * m + 1, by omega⟩ = 0 from hGl _, mul_zero]

end

/-! ## Section 6: Effectual Topological Complexity of Spheres -/

noncomputable section
open Quotient (inductionOn sound)
open Set Filter Metric Finset ContinuousMap
open scoped unitInterval
open Real (sqrt sq_sqrt sqrt_pos sqrt_nonneg sqrt_sq norm_eq_abs norm_of_nonneg)

private lemma kGroup_triple_zero {a b c k : ℕ} (hk : a + (b + c) = 2 * k + 1) {w : KGrp (Sph a
    × (Sph b × Sph c))} (ha : kMap ⟨(sBase a, ·), by fun_prop⟩ w = 0) (hb : kMap ⟨fun p : Sph a ×
    Sph c => (p.1, sBase b, p.2), by fun_prop⟩ w = 0) (hc : kMap ⟨fun p : Sph a × Sph b => (p.1,
    p.2, sBase c), by fun_prop⟩ w = 0) : w = 0 := by
  have := t2_collapsePt (isClosed_wedge (sBase b) (sBase c))
  obtain ⟨u, hu0, rfl⟩ := kGroup_prod_smash_lift (sBase a) (sBase b) (sBase c) hb hc
  have hua : kMap ⟨(sBase a, ·), by fun_prop⟩ u = 0 :=
    kMap_smMap_inj (sBase b) (sBase c) ((mem_kRed_pt _ _).mpr <| (kMap_comp ..).trans
      <|
        (kMap_comp ⟨(·, smBase _ _), by fun_prop⟩ (ptMap (sBase a)) u).symm.trans
          (by simp [hu0]))
      (by rwa [kMap_comp] at ha ⊢)
  obtain ⟨y, hy, rfl⟩ := kGroup_smash_lift (sBase a) (smBase (sBase b) (sBase c)) hua hu0
  let e : Smash (Sph a) _ (sBase a) (smBase (sBase b) (sBase c)) ≃ₜ Sph (2 * k + 1) :=
    ((smashHomeoCongr (.refl _) (sphSm b c) rfl (sphSmash_base b c)).trans
      (sphSm a (b + c))).trans (sCastEqv hk)
  have heb : e.symm (sBase (2 * k + 1)) = smBase _ _ := e.symm_apply_eq.mpr
    ((congr_arg (sCast hk) (sphSmash_base a (b + c))).trans (sCast_base hk)).symm
  rw [(kMap_homeo_zero e.symm).mp (kRed_odd k (kMap_kRed (toCM e.symm) heb hy)),
    map_zero, map_zero]

/-! ### Planner-to-Odd-Map Extraction and Sharp Lower Bounds -/

private def HasPlannerPriv (n r : ℕ) : Prop :=
  ∃ U : Fin (r + 1) → Set (Sph n × SphOrbit n), (∀ z, ∃ i, z ∈ U i) ∧ ∀ i, IsOpen (U i) ∧ ∃ H : (U i
    × I) → Sph n, Continuous H ∧ ∀ z : U i, H (z, 0) = z.1.1 ∧ Quotient.mk (sphAntipodal n) (H (z,
    1)) = z.1.2
private lemma odd_of_planner {n r : ℕ} (hp : HasPlannerPriv n r) : ∃ (g : C(Sph n × Sph n,
    Sph r)) (W : Bool → Fin (r + 1) → Set (Sph n × Sph n)),
      (∀ x y, g (x, negSph n y) = negSph r (g (x, y))) ∧
      (∀ s i p, 0 < cond s 1 (-1 : ℝ) * (g p).1 i → p ∈ W s i) ∧ ∀ s i, ∃ Hs : C(W s i × I, Sph n),
        (∀ w, Hs (w, 0) = w.1.1) ∧ (∀ w, Hs (w, 1) = cond s w.1.2 (negSph n w.1.2)) := by
  classical
  rcases hp with ⟨U, hcov, hU⟩; choose hUo H hHc hHend using hU
  let qO (p : Sph n × Sph n) : Sph n × SphOrbit n := (p.1, Quotient.mk (sphAntipodal n) p.2)
  have hqO : Continuous qO := continuous_fst.prodMk (continuous_quot_mk.comp continuous_snd)
  have hne (y : Sph n) : y ≠ negSph n y := fun h => by
    have h0 : y.1 = 0 := PiLp.ext fun j =>
      add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp (congr_arg (·.1.ofLp j) h))
    simpa [h0] using mem_sphere_zero_iff_norm.mp y.2
  let W (s : Bool) (i) : Set (Sph n × Sph n) :=
    {p | ∃ h : qO p ∈ U i, H i (⟨qO p, h⟩, 1) = cond s p.2 (negSph n p.2)}
  have hsp (i p) (h : qO p ∈ U i) := Quotient.exact (s := sphAntipodal n) (hHend i ⟨qO p, h⟩).2
  have hWo (s i) : IsOpen (W s i) := by
    rw [show W s i = Subtype.val '' {v : qO ⁻¹' U i | H i (⟨qO v.1, v.2⟩, 1) ≠ cond (!s) v.1.2
        (negSph n v.1.2)} from Set.ext fun p =>
      ⟨fun ⟨h, he⟩ => ⟨⟨p, h⟩, by
         cases s; exacts [fun k => hne p.2 (k.symm.trans he), fun k => hne p.2 (he.symm.trans k)],
         rfl⟩,
       fun ⟨⟨_, h⟩, hn, e⟩ => e ▸ ⟨h, by
        cases s; exacts [(hsp i _ h).resolve_left hn, (hsp i _ h).resolve_right hn]⟩⟩]
    exact ((hUo i).preimage hqO).isOpenMap_subtype_val _ <| isOpen_ne_fun ((hHc i).comp (((hqO.comp
      continuous_subtype_val).subtype_mk _).prodMk continuous_const))
      (by cases s <;> simp only [Bool.not_false, Bool.not_true, Bool.cond_true, Bool.cond_false] <;>
        fun_prop)
  let inv2 (p : Sph n × Sph n) := (p.1, negSph n p.2)
  have hinv (p) : inv2 (inv2 p) = p := Prod.ext rfl (Subtype.ext (neg_neg p.2.1))
  have hqOi (p) : qO (inv2 p) = qO p := Prod.ext rfl (sound (.inr rfl))
  have hsw (s i p) : inv2 p ∈ W s i ↔ p ∈ W (!s) i := by
    have go (t q) : inv2 q ∈ W t i → q ∈ W (!t) i := fun ⟨h, he⟩ =>
      ⟨hqOi q ▸ h, (congr_arg (fun z : U i => H i (z, 1))
        (Subtype.ext (a1 := ⟨qO q, hqOi q ▸ h⟩) (a2 := ⟨qO (inv2 q), h⟩) (hqOi q).symm)).trans
        (by cases t <;> simpa [inv2, negSph, Subtype.ext_iff, neg_neg] using he)⟩
    exact ⟨go s p, fun h => by simpa using go (!s) (inv2 p) (by rwa [hinv])⟩
  have hiso : Isometry inv2 := .of_dist_eq fun p q => by
    simp only [Prod.dist_eq, inv2]; congr 1
    change ‖-p.2.1 - -q.2.1‖ = ‖p.2.1 - q.2.1‖; rw [← neg_sub', norm_neg, norm_sub_rev]
  have hdj (i p) : p ∈ W true i → p ∈ W false i → False := fun a b => hne p.2 (a.2.symm.trans b.2)
  have hneC (s i) : (W s i)ᶜ.Nonempty := by
    let p₀ : Sph n × Sph n := (sBase n, sBase n)
    exact if h : p₀ ∈ W s i then ⟨inv2 p₀, fun h2 => by
      cases s; exacts [hdj i p₀ ((hsw false i p₀).mp h2) h, hdj i p₀ h ((hsw true i p₀).mp h2)]⟩
      else ⟨p₀, h⟩
  let dW (s i p) : ℝ := infDist p (W s i)ᶜ
  have hdp (s i p) : 0 < dW s i p ↔ p ∈ W s i := by
    rw [← (hWo s i).isClosed_compl.notMem_iff_infDist_pos (hneC s i), notMem_compl_iff]
  have hds (s i p) : dW s i (inv2 p) = dW (!s) i p := by
    dsimp only [dW]; rw [show (W s i)ᶜ = inv2 '' (W (!s) i)ᶜ from Set.ext fun q =>
      ⟨fun hq => ⟨inv2 q, fun k => hq (by simpa [hinv] using (hsw s i (inv2 q)).mpr k), hinv q⟩,
       fun ⟨_, hq', he⟩ => he ▸ mt (hsw s i _).mp hq'⟩, infDist_image hiso]
  let F (i p) := dW true i p - dW false i p
  have hFc (i) : Continuous (F i) := (continuous_infDist_pt _).sub (continuous_infDist_pt _)
  have hFo (i p) : F i (inv2 p) = -F i p := by simp [F, hds]
  have hpos (p) : 0 < ∑ i, F i p ^ 2 := by
    obtain ⟨i, hi⟩ := hcov (qO p)
    have hF : F i p ≠ 0 := (hsp i p hi).elim
      (fun h => by linarith [(hdp true i p).mpr ⟨hi, h⟩,
        (not_lt.mp fun b => hdj i p ⟨hi, h⟩ ((hdp false i p).mp b)),
        infDist_nonneg (x := p) (s := (W false i)ᶜ)])
      (fun h => by linarith [(hdp false i p).mpr ⟨hi, h⟩,
        (not_lt.mp fun a => hdj i p ((hdp true i p).mp a) ⟨hi, h⟩),
        infDist_nonneg (x := p) (s := (W true i)ᶜ)])
    exact (sq_pos_of_ne_zero hF).trans_le (single_le_sum (f := fun j => F j p ^ 2) (fun _ _ =>
      sq_nonneg _) (mem_univ i))
  let N (p) := sqrt (∑ i, F i p ^ 2); have hNp (p) : 0 < N p := sqrt_pos.mpr (hpos p)
  refine ⟨⟨fun p => sMk (fun i => F i p / N p)
      (by simp [div_pow, ← sum_div, N, sq_sqrt (hpos p).le, (hpos p).ne']),
    (cEucMk fun i => (hFc i).div (by fun_prop) fun p => (hNp p).ne').subtype_mk _⟩, W,
    fun x y => sExt fun i => by
      change F i (inv2 (x, y)) / N (inv2 (x, y)) = -(F i (x, y) / N (x, y))
      simp only [N, hFo, neg_sq, neg_div],
    fun s i p h => (hdp s i p).mp <| by
      have h1 : 0 < cond s 1 (-1 : ℝ) * F i p := by
        simpa [mul_assoc, div_mul_cancel₀ _ (hNp p).ne'] using mul_pos h (hNp p)
      cases s <;> dsimp [F, cond] at h1 <;> linarith [infDist_nonneg (x := p) (s := (W true i)ᶜ),
        infDist_nonneg (x := p) (s := (W false i)ᶜ)],
    fun s i => ⟨⟨fun q => H i (⟨qO q.1.1, q.1.2.1⟩, q.2), by fun_prop⟩, fun _ => (hHend i _).1, fun
      w => w.2.2⟩⟩
private lemma le_of_hasPlanner {n r : ℕ} (hp : HasPlannerPriv n r) : n ≤ r := by
  by_contra hlt; obtain ⟨g, _, hodd, _, _⟩ := odd_of_planner hp
  exact borsuk_lt (by omega) ⟨(g ⟨sBase n, ·⟩), by fun_prop⟩ (hodd _)
private lemma no_plan_even {m : ℕ} (hm : 1 ≤ m) : ¬ HasPlannerPriv (2 * m) (2 * m) := by
  intro hp; obtain ⟨g, W, hodd, hgW, hHW⟩ := odd_of_planner hp
  let S := Sph (2 * m); let b := sBase (2 * m); let p₁ : C(S × S, S) := ⟨Prod.fst, continuous_fst⟩
  let p₂ : C(S × S, S) := ⟨Prod.snd, continuous_snd⟩
  let u₁ := kMap p₁ (bGen m); let u₂ := kMap p₂ (bGen m); let v := kMap g (bGen m)
  have hcov (s : Bool) : cond s (u₁ - u₂) (u₁ + u₂) * v = 0 := by
    let sg : ℝ := cond s 1 (-1)
    have hsg : Continuous fun p : S × S => sg * (g p).1 0 := by fun_prop
    have hC : IsClosed {p | 1 / 2 ≤ sg * (g p).1 0} := isClosed_le continuous_const hsg
    have hD : IsClosed {p | sg * (g p).1 0 ≤ 1 / 2} := isClosed_le hsg continuous_const
    have := isCompact_iff_compactSpace.mp hC.isCompact
    have := isCompact_iff_compactSpace.mp hD.isCompact
    refine kMul_zero_of_cover hC hD (eq_univ_of_forall fun p => (le_total (sg * (g p).1 0) (1 /
      2)).symm) ?_ ?_
    · obtain ⟨Hs, h0, h1⟩ := hHW s 0
      have hh : MapsHomotopic (p₁.comp (inMap _))
          ((cond s (.id S) (negSph _)).comp (p₂.comp (inMap _))) :=
        ⟨Hs.comp ⟨fun q : {p | 1 / 2 ≤ sg * (g p).1 0} × I => (⟨q.1.1, hgW s 0 _
          (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) q.1.2)⟩, q.2),
          by fun_prop⟩,
          fun _ => h0 _, fun _ => by cases s <;> exact h1 _⟩
      cases s <;> simp only [u₁, u₂, Bool.cond_true, Bool.cond_false, map_sub, map_add, kMap_comp,
        kMap_of_hom hh]
      · rw [← kMap_comp, kDeg_spec hm, kDeg_negSph hm]; simp
      · exact sub_self _
    · refine (kMap_comp ..).trans (kMap_eq_zero_of_avoid (by omega) _ (cond s (sphNorth _) b)
        (fun d hd => ?_) (bGen_mem m))
      have h1 := congr_arg (·.1 0) hd; have h2 : sg * (g d.1).1 0 ≤ 1 / 2 := d.2
      cases s <;> simp [sg, inMap, sphNorth, b, sBase] at h1 h2 <;> linarith
  let g₁ : C(S, S) := ⟨(g ⟨·, b⟩), by fun_prop⟩; let g₂ : C(S, S) := ⟨(g ⟨b, ·⟩), by fun_prop⟩
  let d₁ := kDeg hm g₁; let d₂ := kDeg hm g₂
  have h0 := kMap_const0 (.const S b) (fun _ => rfl) (bGen_mem m)
  obtain ⟨y, hy, hwy⟩ := kGroup_smash_lift b b (w := v - d₁ • u₁ - d₂ • u₂)
    (by simp only [v, u₁, u₂, map_sub, map_zsmul, kMap_comp]
        rw [show p₁.comp _ = .const S b from rfl, show p₂.comp _ = .id S from rfl,
          show g.comp _ = g₂ from rfl, h0, kMap_id, kDeg_spec hm g₂]; simp [d₂])
    (by simp only [v, u₁, u₂, map_sub, map_zsmul, kMap_comp]
        rw [show p₂.comp _ = .const S b from rfl, show p₁.comp _ = .id S from rfl,
          show g.comp _ = g₁ from rfl, h0, kMap_id, kDeg_spec hm g₁]; simp [d₁])
  let eT : Smash S S b b ≃ₜ Sph (2 * (2 * m)) :=
    (sphSm (2 * m) (2 * m)).trans (sCastEqv (by omega))
  have heTb : eT (smBase b b) = sBase _ :=
    (congr_arg (sCast (by omega : 2 * m + 2 * m = 2 * (2 * m)))
      (sphSmash_base _ _)).trans (sCast_base _)
  have hu12 : kMap ((toCM eT).comp (smMap b b)) (bGen (2 * m)) = u₁ * u₂ := by
    rw [show (toCM eT).comp (smMap b b) = (sCast (by omega)).comp
      (sphSmRaw (2 * m) (2 * m)) from ext fun _ => rfl]
    exact (show ∀ k (e : m + m = k), kMap ((sCast (by omega : 2 * m + 2 * m = 2 * k)).comp
      (sphSmRaw (2 * m) (2 * m))) (bGen k) = u₁ * u₂ by
        rintro _ rfl; exact bottGen_add_pull m m) (2 * m) (two_mul m).symm
  obtain ⟨c, hc⟩ := kRed_even_zsmul (2 * m) (kMap_kRed (toCM eT.symm) (eT.symm_apply_eq.mpr
    heTb.symm) hy)
  have hwc : v = d₁ • u₁ + d₂ • u₂ + c • (u₁ * u₂) := by
    have hyc : y = kMap (toCM eT) (c • bGen (2 * m)) := by
      simpa [kMap_comp, show (toCM eT.symm).comp (toCM eT) = .id _ from ext
        eT.symm_apply_apply, kMap_id] using congr_arg (kMap (toCM eT)) hc
    rw [hyc, map_zsmul, map_zsmul, kMap_comp, hu12] at hwy; linear_combination -hwy
  have hsum : (2 * d₂) • (u₁ * u₂) = 0 := by
    have h2 : (2 : ℤ) • (u₁ * v) = 0 := by
      have ht : (u₁ - u₂) * v = 0 := hcov true; have hf : (u₁ + u₂) * v = 0 := hcov false
      rw [two_zsmul]; linear_combination ht + hf
    have hu1 : u₁ * u₁ = 0 := by rw [← map_mul, bGen_sq hm, map_zero]
    rw [hwc] at h2; simpa only [mul_add, mul_smul_comm, ← mul_assoc u₁ u₁, hu1, zero_mul, smul_zero,
      zero_add, add_zero, smul_add, smul_smul] using h2
  rw [← hu12, ← map_zsmul, ← kMap_comp] at hsum
  have := zsmul_bottGen_zero <| (kMap_homeo_zero eT).mp <|
    kMap_smMap_inj b b (kMap_kRed _ heTb (zsmul_mem (bGen_mem _) _)) hsum
  obtain ⟨_, _⟩ := odd_kDeg_of_odd hm g₂ (hodd b); omega
private lemma sphSmash_top_swap {m : ℕ} (hm : 1 ≤ m) (x y : Sph (2 * m - 1)) (s t : Sph 1) :
    let sm : C(Sph (2 * m - 1) × Sph 1, Sph (2 * m)) :=
      (sCast (by omega)).comp (sphSmRaw (2 * m - 1) 1)
    sCast (by omega : 2 * m + 2 * m = 2 * (2 * m))
        (sphSmRaw (2 * m) (2 * m) (sm (x, t), sm (y, s))) =
      swCoord (2 * (2 * m)) ⟨2 * m, by omega⟩ ⟨4 * m, by omega⟩
        (sCast (by omega) (sphSmRaw (2 * m) (2 * m) (sm (x, s), sm (y, t)))) := by
  intro sm; have hn : 2 * m - 1 + 1 = 2 * m := by omega
  have hsb (u : Sph (2 * m - 1)) (a : Sph 1) :
      sm (u, a) = sBase (2 * m) ↔ u = sBase (2 * m - 1) ∨ a = sBase 1 :=
    ⟨fun h => (sphSmRaw_base u a).mp
      ((sCastEqv hn).injective (h.trans (sCast_base hn).symm)),
     fun h => (congr_arg _ ((sphSmRaw_base u a).mpr h)).trans (sCast_base hn)⟩
  by_cases h : x = sBase (2 * m - 1) ∨ y = sBase (2 * m - 1) ∨ t = sBase 1 ∨ s = sBase 1
  · rw [(sphSmRaw_base _ _).mpr (by
        simp only [hsb]; rcases h with h | h | h | h <;> simp [h]),
      (sphSmRaw_base _ _).mpr (by
        simp only [hsb]; rcases h with h | h | h | h <;> simp [h]),
      sCast_base (by omega : 2 * m + 2 * m = 2 * (2 * m))]
    refine sExt fun k => ?_
    have h20 : (⟨2 * m, by omega⟩ : Fin (2 * (2 * m) + 1)) ≠ 0 := Fin.ne_of_val_ne (by dsimp; omega)
    have h40 : (⟨4 * m, by omega⟩ : Fin (2 * (2 * m) + 1)) ≠ 0 := Fin.ne_of_val_ne (by dsimp; omega)
    change (if k = 0 then (-1 : ℝ) else 0) = if Equiv.swap _ _ k = 0 then -1 else 0
    by_cases h1 : k = ⟨2 * m, by omega⟩; · rw [h1, Equiv.swap_apply_left, if_neg h20, if_neg h40]
    by_cases h2 : k = ⟨4 * m, by omega⟩; · rw [h2, Equiv.swap_apply_right, if_neg h40, if_neg h20]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rcases not_or.mp h with ⟨hx, h⟩; rcases not_or.mp h with ⟨hy, h⟩
    rcases not_or.mp h with ⟨ht, hs⟩
    have hsi {u a} (hu : u ≠ sBase _) (ha : a ≠ sBase 1) (i : Fin (2 * m)) :
        sterInv (sm (u, a)) i = finCat (sterInv u) (sterInv a) ⟨i.1, by omega⟩ := by
      rw [show sm (u, a) = sCast hn (stereo _) from congr_arg (sCast hn) (sphSmRaw_stereo
        hu ha)]
      exact congr_fun (stereoInv_stereo _) ⟨i.1, by omega⟩
    have hne {u a} (hu : u ≠ sBase _) (ha : a ≠ sBase 1) : sm (u, a) ≠ sBase _ :=
      fun e => ((hsb u a).mp e).elim hu ha
    rw [sphSmRaw_stereo (hne hx ht) (hne hy hs), sphSmRaw_stereo (hne hx hs) (hne hy
      ht)]
    let wL := finCat (sterInv (sm (x, t))) (sterInv (sm (y, s)))
    let wR := finCat (sterInv (sm (x, s))) (sterInv (sm (y, t)))
    let i1 : Fin (2 * m + 2 * m) := ⟨2 * m - 1, by omega⟩
    let i2 : Fin (2 * m + 2 * m) := ⟨4 * m - 1, by omega⟩
    have hL1 {u a} (hu : u ≠ sBase _) (ha : a ≠ sBase 1) :
        sterInv (sm (u, a)) ⟨2 * m - 1, by omega⟩ = sterInv a 0 := by
      simp only [hsi hu ha, finCat, show ¬(2 * m - 1 < 2 * m - 1) by omega, ↓reduceDIte]
      exact congr_arg _ (Subsingleton.elim _ _)
    let e := Equiv.swap i1 i2
    have hw (i : Fin (2 * m + 2 * m)) : wL i = wR (e i) := by
      by_cases c1 : i = i1
      · subst c1; simp only [wL, wR, e, i1, i2, Equiv.swap_apply_left, finCat,
          show 2 * m - 1 < 2 * m by omega, show ¬(4 * m - 1 < 2 * m) by omega, ↓reduceDIte]
        exact (hL1 hx ht).trans ((congr_arg _ (Fin.ext (by dsimp; omega))).trans (hL1 hy ht)).symm
      · by_cases c2 : i = i2
        · subst c2; simp only [wL, wR, e, i1, i2, Equiv.swap_apply_right, finCat,
            show 2 * m - 1 < 2 * m by omega, show ¬(4 * m - 1 < 2 * m) by omega, ↓reduceDIte]
          exact ((congr_arg _ (Fin.ext (by dsimp; omega))).trans (hL1 hy hs)).trans (hL1 hx hs).symm
        · rw [Equiv.swap_apply_of_ne_of_ne c1 c2]
          have : i.1 ≠ 2 * m - 1 ∧ i.1 ≠ 4 * m - 1 :=
            ⟨fun h => c1 (Fin.ext h), fun h => c2 (Fin.ext h)⟩
          by_cases hlt : i.1 < 2 * m
          · simp [wL, wR, finCat, hlt, hsi hx ht, hsi hx hs, show i.1 < 2 * m - 1 by omega]
          · simp [wL, wR, finCat, hlt, hsi hy hs, hsi hy ht, show i.1 - 2 * m < 2 * m - 1 by omega]
    have hsum : ∑ i, wL i ^ 2 = ∑ i, wR i ^ 2 :=
      (sum_congr rfl fun i _ => by rw [hw]).trans (Equiv.sum_comp e fun i => wR i ^ 2)
    refine sExt fun k => ?_
    let sk := Equiv.swap (⟨2 * m, by omega⟩ : Fin (2 * (2 * m) + 1)) ⟨4 * m, by omega⟩ k
    change (stereo wL).1 ⟨k.1, _⟩ = (stereo wR).1 ⟨sk.1, _⟩
    have hskv : sk.1 = if k.1 = 2 * m then 4 * m else if k.1 = 4 * m then 2 * m else k.1 := by
      simp only [sk, Equiv.swap_apply_def, Fin.ext_iff]; split_ifs <;> rfl
    have hsk0 : sk.1 = 0 ↔ k.1 = 0 := by rw [hskv]; split_ifs <;> omega
    by_cases hk0 : k.1 = 0
    · dsimp only [stereo]; rw [dif_pos hk0, dif_pos (hsk0.mpr hk0), hsum]
    · dsimp only [stereo]; rw [dif_neg hk0, dif_neg (mt hsk0.mp hk0), hsum, hw]
      refine congr_arg (fun j => 2 * wR j / (1 + ∑ i, wR i ^ 2)) (Fin.ext ?_)
      have hklt : k.1 < 4 * m + 1 := by have := k.2; omega
      have ha : (⟨k.1 - 1, by omega⟩ : Fin (2 * m + 2 * m)) = i1 ↔ k.1 = 2 * m := by
        simp only [Fin.ext_iff, i1]; omega
      have hb : (⟨k.1 - 1, by omega⟩ : Fin (2 * m + 2 * m)) = i2 ↔ k.1 = 4 * m := by
        simp only [Fin.ext_iff, i2]; omega
      change (if _ = i1 then i2 else if _ = i2 then i1 else _).1 = sk.1 - 1
      rw [hskv]; simp only [ha, hb]; split_ifs <;> dsimp [i1, i2]
private lemma kMap_smash_zero {A B C D E : Type} [TopologicalSpace A] [CompactSpace A]
    [T2Space A] [TopologicalSpace B] [CompactSpace B] [T2Space B] [TopologicalSpace C] [CompactSpace
    C] [T2Space C] [TopologicalSpace D] [TopologicalSpace E] {b₀ : B} {c₀ : C} {d₀ : D} {e₀ : E}
    [T2Space (Smash B C b₀ c₀)] (e1 : Smash B C b₀ c₀ ≃ₜ D) (he1 : e1 (smBase b₀ c₀) = d₀) (sm :
    C(B × C, D)) (hsm : ∀ p, e1 (smMap b₀ c₀ p) = sm p) {z : KGrp E} (hz : z ∈ KRed E e₀) (a₀ :
    A) (k : C(A × D, E)) (hk : ∀ a, k (a, d₀) = e₀) (h0 : kMap (k.comp ((ContinuousMap.id A).prodMap
    sm)) z = 0) : kMap k z = 0 :=
  (kMap_homeo_zero ((Homeomorph.refl A).prodCongr e1)).mp <| (kMap_comp ..).trans <|
    kMap_prod_smash_inj a₀ b₀ c₀ (w := kMap (k.comp ((ContinuousMap.id A).prodMap (toCM e1)))
    z) ((kMap_comp ..).trans (kMap_const0 _
        (fun a => (congr_arg (k ⟨a, ·⟩) he1).trans (hk a)) hz)) (by
      rwa [kMap_comp, show (k.comp ((ContinuousMap.id A).prodMap (toCM e1))).comp
        ((ContinuousMap.id A).prodMap (smMap b₀ c₀)) = k.comp ((ContinuousMap.id A).prodMap sm)
        from ext fun p => congr_arg (k ⟨p.1, ·⟩) (hsm p.2)])
private lemma kMap_smash4_inj {m : ℕ} (hm : 1 ≤ m) {c : ℤ} (h : c • kMap ((sCast (by omega : 2
    * m + 2 * m = 2 * (2 * m))).comp
      ((sphSmRaw (2 * m) (2 * m)).comp
        (((sCast (by omega : 2 * m - 1 + 1 = 2 * m)).comp (sphSmRaw (2 * m - 1) 1)).prodMap
         ((sCast (by omega : 2 * m - 1 + 1 = 2 * m)).comp (sphSmRaw (2 * m - 1) 1)))))
      (bGen (2 * m)) = 0) : c = 0 := by
  let n := 2 * m - 1; have hn : n + 1 = 2 * m := by omega
  have := t2_collapsePt (isClosed_wedge (sBase n) (sBase 1))
  obtain ⟨sm, hsme⟩ : ∃ s : C(Sph n × Sph 1, Sph (2 * m)), s = (sCast hn).comp (sphSmRaw n 1)
    := ⟨_, rfl⟩
  obtain ⟨e1, he1, hsm⟩ : ∃ e1 : Smash (Sph n) (Sph 1) (sBase n) (sBase 1) ≃ₜ Sph (2 * m), e1
    (smBase _ _) = sBase (2 * m) ∧ ∀ p, e1 (smMap (sBase n) (sBase 1) p) = sm p :=
    ⟨(sphSm n 1).trans (sCastEqv hn), (congr_arg _ (sphSmash_base n 1)).trans
    (sCast_base hn), fun p => hsme ▸ congr_arg (sCast hn) (sphSmash_map n 1 p.1 p.2)⟩
  obtain ⟨e2, he2, he2m⟩ : ∃ e2 : Smash (Sph (2 * m)) (Sph (2 * m)) (sBase _) (sBase _) ≃ₜ Sph
      (2 * (2 * m)), e2 (smBase _ _) = sBase _ ∧
      ∀ p, e2 (smMap _ _ p) = sCast (by omega) (sphSmRaw (2 * m) (2 * m) p) :=
    ⟨(sphSm _ _).trans (sCastEqv (by omega)),
      (congr_arg (sCast (by omega : 2 * m + 2 * m = 2 * (2 * m)))
        (sphSmash_base _ _)).trans (sCast_base _),
      fun p => congr_arg (sCast _) (sphSmash_map _ _ p.1 p.2)⟩
  let f2 : C(Sph (2 * m) × Sph (2 * m), Sph (2 * (2 * m))) :=
    (sCast (by omega)).comp (sphSmRaw _ _)
  let z := c • bGen (2 * m)
  have hz : z ∈ KRed _ (sBase _) := zsmul_mem (bGen_mem (2 * m)) c
  have hfb {x y} (hxy : x = sBase _ ∨ y = sBase _) : f2 (x, y) = sBase _ :=
    (congr_arg (sCast (by omega : 2 * m + 2 * m = 2 * (2 * m)))
      ((sphSmRaw_base x y).mpr hxy)).trans (sCast_base _)
  obtain ⟨f2', hf2⟩ : ∃ f : C(Sph (2 * m) × Sph (2 * m), Sph (2 * (2 * m))), f = f2 := ⟨f2, rfl⟩
  have hf2b {x y} (hxy : x = sBase _ ∨ y = sBase _) : f2' (x, y) = sBase _ := hf2 ▸ hfb hxy
  have h1 := kMap_smash_zero e1 he1 sm hsm hz (sBase n, sBase 1)
    (f2'.comp (sm.prodMap (.id _))) (fun _ => hf2b (.inr rfl))
    (by rw [hf2, hsme, map_zsmul]; exact h)
  let sw : C(Sph (2 * m) × Sph (2 * m), _) := ⟨Prod.swap, continuous_swap⟩
  have h2 := kMap_smash_zero e1 he1 sm hsm hz (sBase _) (f2'.comp sw)
    (fun _ => hf2b (.inl rfl)) (by
      rw [show (f2'.comp sw).comp ((ContinuousMap.id _).prodMap sm) =
        (f2'.comp (sm.prodMap (.id _))).comp ⟨Prod.swap, continuous_swap⟩ from ext fun p =>
          congr_arg f2' (by cases p; rfl), ← kMap_comp, h1, map_zero])
  have h2 : kMap f2 z = 0 := by
    rw [← hf2, show f2' = (f2'.comp sw).comp sw from ext fun p =>
      congr_arg f2' (by cases p; rfl), ← kMap_comp, h2, map_zero]
  exact zsmul_bottGen_zero <| (kMap_homeo_zero e2).mp <|
    kMap_smMap_inj _ _ (kMap_kRed (toCM e2) he2 hz) <| by
      rwa [kMap_comp, show (toCM e2).comp (smMap _ _) = f2 from ext he2m]
private lemma kMap_suspOdd_pull {m : ℕ} (hm : 1 ≤ m) {sm : C(Sph (2 * m - 1) × Sph 1, Sph (2 * m))}
    (hsm : sm = (sCast (by omega)).comp (sphSmRaw (2 * m - 1) 1))
    {R : C(Sph (2 * m - 1), Sph (2 * m - 1))} (HR : C(Sph (2 * m - 1) × I, Sph (2 * m - 1)))
    (hHR0 : ∀ y, HR (y, 0) = R y) (hHR1 : ∀ y, HR (y, 1) = y)
    (f : C(Sph (2 * m - 1), Sph (2 * m - 1))) (hf : R (f (sBase _)) = sBase _) :
    kMap (sm.comp ((R.comp f).prodMap (.id _))) (bGen m) =
      kDeg hm (oSusp hm f) • kMap sm (bGen m) := by
  have hnm : 2 * m - 1 + 1 = 2 * m := by omega
  let pSf := (sCast hnm).comp ((ptSusp 1 (R.comp f) hf).comp (sCast hnm.symm))
  have hch {a b : C(Sph (2 * m - 1 + 1), Sph (2 * m - 1 + 1))} (H : C(_ × I, _))
      (h0 : ∀ x, H (x, 0) = a x) (h1 : ∀ x, H (x, 1) = b x) :
      kDeg hm ((sCast hnm).comp (a.comp (sCast hnm.symm))) =
        kDeg hm ((sCast hnm).comp (b.comp (sCast hnm.symm))) :=
    kDeg_hom hm ((sCast hnm).comp (H.comp ((sCast hnm.symm).prodMap (.id I))))
      (fun _ => congr_arg (sCast hnm) (h0 _)) fun _ => congr_arg (sCast hnm) (h1 _)
  obtain ⟨Hp, hp0, hp1⟩ := freeSusp_hom_ptSusp (R.comp f) hf
  obtain ⟨Gs, s0, s1⟩ := freeSusp_hom (f := R.comp f) (g := f)
    ⟨fun q => HR (f q.1, q.2), by fun_prop⟩ (fun _ => hHR0 _) fun _ => hHR1 _
  have heq : sm.comp ((R.comp f).prodMap (.id _)) = pSf.comp sm := ext fun ⟨x, t⟩ => by
    rw [hsm]; exact congr_arg (sCast hnm)
      (((congr_arg (ptSusp 1 (R.comp f) hf) (sExt fun _ => rfl)).trans
        (ptSusp_raw 1 (R.comp f) hf x t)).symm)
  rw [heq, ← kMap_comp, kDeg_spec hm pSf, ← hch Hp hp0 hp1, hch Gs s0 s1, map_zsmul]; rfl
private lemma plan_odd_imp {m : ℕ} (hm : 1 ≤ m) (hp : HasPlannerPriv (2 * m - 1) (2 * m - 1))
    : m = 1 ∨ m = 2 ∨ m = 4 := by
  obtain ⟨g, W, hodd, hgW, hHW⟩ := odd_of_planner hp
  let n := 2 * m - 1; have hnm : n + 1 = 2 * m := by omega
  let Sn := Sph n; let bn := sBase n; let b1 := sBase 1; let be := sBase (2 * m)
  let g₁ : C(Sn, Sn) := ⟨(g ⟨·, bn⟩), by fun_prop⟩
  let g₂ : C(Sn, Sn) := ⟨(g ⟨bn, ·⟩), by fun_prop⟩
  have hodd₂ := odd_kDeg_suspOdd hm g₂ (hodd bn)
  obtain ⟨Rrot, hRb, HR, hHR0, hHR1⟩ := sph_rot (by omega : 1 ≤ n) (g (bn, bn))
  let d₁ := kDeg hm (oSusp hm g₁); let d₂ := kDeg hm (oSusp hm g₂)
  obtain ⟨sm, hsm⟩ : ∃ sm : C(Sn × Sph 1, Sph (2 * m)), sm = (sCast hnm).comp (sphSmRaw n 1) :=
      ⟨_, rfl⟩
  have hsb {x t} (h : x = bn ∨ t = b1) : sm (x, t) = be := by
    rw [hsm]; exact (congr_arg _ ((sphSmRaw_base x t).mpr h)).trans (sCast_base hnm)
  have h0c {A} [TopologicalSpace A] (f : C(A, Sph (2 * m))) (hf : ∀ p, f p = be) :
      kMap f (bGen m) = 0 := kMap_const0 f hf (bGen_mem m)
  have hps := kMap_suspOdd_pull hm hsm HR hHR0 hHR1
  have hv3 : kMap (sm.comp ⟨fun p : Sn × (Sn × Sph 1) => (Rrot (g (p.1, p.2.1)), p.2.2),
      by fun_prop⟩) (bGen m) =
        d₁ • kMap (sm.comp ⟨fun p => (p.1, p.2.2), by fun_prop⟩) (bGen m) +
        d₂ • kMap (sm.comp ⟨fun p => (p.2.1, p.2.2), by fun_prop⟩) (bGen m) :=
    sub_eq_zero.mp <| kGroup_triple_zero (k := 2 * m - 1) (by omega)
      (by simp only [map_sub, map_add, map_zsmul, kMap_comp]
          rw [h0c ((sm.comp ⟨fun p : Sn × (Sn × Sph 1) => (p.1, p.2.2), by fun_prop⟩).comp _)
            fun _ => hsb (.inl rfl), smul_zero, zero_add]; exact sub_eq_zero.mpr (hps g₂ hRb))
      (by simp only [map_sub, map_add, map_zsmul, kMap_comp]
          rw [h0c ((sm.comp ⟨fun p : Sn × (Sn × Sph 1) => (p.2.1, p.2.2), by fun_prop⟩).comp _)
            fun _ => hsb (.inl rfl), smul_zero, add_zero]; exact sub_eq_zero.mpr (hps g₁ hRb))
      (by simp only [map_sub, map_add, map_zsmul, kMap_comp]
          rw [h0c ((sm.comp ⟨fun p : Sn × (Sn × Sph 1) => (Rrot (g (p.1, p.2.1)), p.2.2),
                by fun_prop⟩).comp _) fun _ => hsb (.inr rfl),
            h0c ((sm.comp ⟨fun p : Sn × (Sn × Sph 1) => (p.1, p.2.2), by fun_prop⟩).comp _)
              fun _ => hsb (.inr rfl),
            h0c ((sm.comp ⟨fun p : Sn × (Sn × Sph 1) => (p.2.1, p.2.2), by fun_prop⟩).comp _)
              fun _ => hsb (.inr rfl), smul_zero, smul_zero, add_zero, sub_self])
  let Z4 := (Sn × Sph 1) × (Sn × Sph 1)
  have kMap_bottGen_mul (a b : C(Z4, Sph (2 * m))) : kMap a (bGen m) * kMap b (bGen m) =
      kMap ((sCast (by omega : 2 * m + 2 * m = 2 * (2 * m))).comp
        ((sphSmRaw _ _).comp (a.prodMk b))) (bGen (2 * m)) := by
    have h1 := congr_arg (kMap (a.prodMk b)) (bottGen_add_pull m m)
    simp only [map_mul, kMap_comp] at h1
    refine h1.symm.trans <| (congr_arg (kMap _ ·) ((show ∀ x y (e : x = y),
      kMap (sCast (by omega : 2 * x = 2 * y)) (bGen y) = bGen x by
        rintro _ _ rfl; exact kMap_id _ _) _ _ (two_mul m).symm)).symm.trans ?_
    rw [kMap_comp]; exact congr_arg (kMap · _) (ext fun q =>
      congr_arg (sCast (by omega)) (sphSmash_map _ _ (a q) (b q)))
  let mkU (f : C(Z4, Sn × Sph 1)) := kMap (sm.comp f) (bGen m)
  let u₁ := mkU pFst; let u₂ := mkU ⟨fun q => (q.2.1, q.1.2), by fun_prop⟩
  let w₁ := mkU ⟨fun q => (q.1.1, q.2.2), by fun_prop⟩; let w₂ := mkU pSnd
  let v := mkU ⟨fun q => (g (q.1.1, q.2.1), q.2.2), by fun_prop⟩
  have hv_eq : v = d₁ • w₁ + d₂ • w₂ := (kMap_of_hom
      (f := sm.comp ⟨fun q : Z4 => (Rrot (g (q.1.1, q.2.1)), q.2.2), by dsimp [Z4]; fun_prop⟩)
      (g := sm.comp ⟨fun q : Z4 => (g (q.1.1, q.2.1), q.2.2), by dsimp [Z4]; fun_prop⟩)
      ⟨⟨fun r : Z4 × I => sm (HR (g (r.1.1.1, r.1.2.1), r.2), r.1.2.2), by dsimp [Z4]; fun_prop⟩,
        fun _ => congr_arg sm (Prod.ext (hHR0 _) rfl),
        fun _ => congr_arg sm (Prod.ext (hHR1 _) rfl)⟩ (bGen m)).symm.trans <| by
    have h3 := congr_arg (kMap ⟨fun q : Z4 => (q.1.1, q.2.1, q.2.2), by dsimp [Z4]; fun_prop⟩) hv3
    simp only [map_add, map_zsmul, kMap_comp] at h3; exact h3
  have hmul : (u₁ - u₂) * v = 0 := by
    have hg0 : Continuous fun q : Z4 => (g (q.1.1, q.2.1)).1 0 := by dsimp [Z4]; fun_prop
    let C1 := {q : Z4 | 1 / 2 ≤ (g (q.1.1, q.2.1)).1 0}
    let D1 := {q : Z4 | (g (q.1.1, q.2.1)).1 0 ≤ 1 / 2}
    have hC : IsClosed C1 := isClosed_le continuous_const hg0
    have hD : IsClosed D1 := isClosed_le hg0 continuous_const
    have := isCompact_iff_compactSpace.mp hC.isCompact
    have := isCompact_iff_compactSpace.mp hD.isCompact
    refine kMul_zero_of_cover hC hD
      (Set.eq_univ_of_forall fun q => le_total (1 / 2) ((g (q.1.1, q.2.1)).1 0)) ?_ ?_
    · obtain ⟨Hp, h0, h1⟩ := hHW true 0
      rw [map_sub, kMap_comp, kMap_comp, kMap_of_hom
        (g := (sm.comp ⟨fun q : Z4 => (q.2.1, q.1.2), by fun_prop⟩).comp (inMap C1))
        ⟨⟨fun r : C1 × I => sm (Hp (⟨(r.1.1.1.1, r.1.1.2.1), hgW true 0 _ (by
            simpa using lt_of_lt_of_le one_half_pos r.1.2)⟩, r.2), r.1.1.1.2),
          by dsimp [C1, Z4]; fun_prop⟩, fun r => congr_arg (sm ⟨·, r.1.1.2⟩) (h0 _),
          fun r => congr_arg (sm ⟨·, r.1.1.2⟩) (h1 _ : Hp _ = r.1.2.1)⟩, sub_self]
    · obtain ⟨Hg, g0, g1⟩ := sph_geo_hom
        (f := ⟨fun d : D1 => g (d.1.1.1, d.1.2.1), by dsimp [D1, Z4]; fun_prop⟩)
        (g := .const _ bn) fun d h0 => by
          have h0' : (g (d.1.1.1, d.1.2.1)).1 + bn.1 = 0 := h0
          have h1 := congr_arg (·.ofLp 0) h0'; rw [PiLp.add_apply, PiLp.zero_apply] at h1
          have h2 : (g (d.1.1.1, d.1.2.1)).1.ofLp 0 ≤ 1 / 2 := d.2
          linarith [h1, h2, show bn.1.ofLp 0 = -1 by simp [bn, sBase]]
      rw [kMap_comp, kMap_of_hom (g := .const D1 be)
        ⟨⟨fun r : D1 × I => sm (Hg r, r.1.1.2.2), by dsimp [D1, Z4]; fun_prop⟩,
          fun r => congr_arg (sm ⟨·, r.1.2.2⟩) (g0 r),
          fun r => (congr_arg (sm ⟨·, r.1.2.2⟩) (g1 r)).trans (hsb (.inl rfl))⟩, h0c _ fun _ => rfl]
  have hdiag : kMap (sm.comp ⟨fun p : Sn × (Sph 1 × Sph 1) => (p.1, p.2.1), by fun_prop⟩)
      (bGen m) * kMap (sm.comp ⟨fun p => (p.1, p.2.2), by fun_prop⟩) (bGen m) = 0 :=
    kGroup_triple_zero (k := m) (by omega)
      (by simp only [map_mul, kMap_comp]
          rw [h0c ((sm.comp _).comp _) fun _ => hsb (.inl rfl), zero_mul])
      (by simp only [map_mul, kMap_comp]
          rw [h0c ((sm.comp _).comp _) fun _ => hsb (.inr rfl), zero_mul])
      (by simp only [map_mul, kMap_comp]
          rw [mul_comm, h0c ((sm.comp _).comp _) fun _ => hsb (.inr rfl), zero_mul])
  have h11 : u₁ * w₁ = 0 := by
    have := congr_arg (kMap ⟨fun q : Z4 => (q.1.1, q.1.2, q.2.2), by dsimp [Z4]; fun_prop⟩) hdiag
    simp only [map_mul, kMap_comp] at this; exact this
  have h22 : u₂ * w₂ = 0 := by
    have := congr_arg (kMap ⟨fun q : Z4 => (q.2.1, q.1.2, q.2.2), by dsimp [Z4]; fun_prop⟩) hdiag
    simp only [map_mul, kMap_comp] at this; exact this
  let top12 := (sCast (by omega : _ = 2 * (2 * m))).comp ((sphSmRaw _ _).comp (sm.prodMap sm))
  have htop : kMap top12 (bGen (2 * m)) = u₁ * w₂ :=
    (kMap_bottGen_mul (sm.comp pFst) (sm.comp pSnd)).symm
  have hu₂w₁ : u₂ * w₁ = -(u₁ * w₂) := by
    let sw := swCoord (2 * (2 * m)) ⟨2 * m, by omega⟩ ⟨4 * m, by omega⟩
    obtain ⟨Hs, a0, a1⟩ := swapCoord_hom_refl (2 * (2 * m))
      (i := ⟨2 * m, by omega⟩) (j := ⟨4 * m, by omega⟩) (Fin.ne_of_val_ne (by dsimp; omega))
    have hsw : kMap (sw.comp top12) (bGen (2 * m)) = w₁ * u₂ :=
      (congr_arg (kMap · _) (ext fun q => by
        have ht := (sphSmash_top_swap hm q.1.1 q.2.1 q.1.2 q.2.2).symm
        dsimp only [sw, top12, comp_apply, prodMap_apply]; rw [hsm]; exact ht)).trans
        (kMap_bottGen_mul (sm.comp ⟨fun q => (q.1.1, q.2.2), by fun_prop⟩)
          (sm.comp ⟨fun q => (q.2.1, q.1.2), by fun_prop⟩)).symm
    rw [← kMap_comp, kDeg_spec (by omega), (kDeg_hom (by omega) Hs a0 a1).symm,
      kDeg_rf (by omega), neg_one_zsmul, map_neg, htop] at hsw
    exact (mul_comm ..).trans hsw.symm
  have hd : d₁ = -d₂ := by
    refine eq_neg_of_add_eq_zero_left (add_comm d₂ d₁ ▸ kMap_smash4_inj hm ?_)
    have halg {R : Type} [Ring R] {a₁ a₂ b₁ b₂ c : R} (hc : c = d₁ • b₁ + d₂ • b₂)
        (e₁ : a₁ * b₁ = 0) (e₂ : a₂ * b₂ = 0) (e₃ : a₂ * b₁ = -(a₁ * b₂))
        (em : (a₁ - a₂) * c = 0) : (d₂ + d₁) • (a₁ * b₂) = 0 := by
      rw [hc, sub_mul, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm,
        mul_smul_comm, e₁, e₂, e₃, smul_zero, smul_zero, zero_add, add_zero, smul_neg,
        sub_neg_eq_add, ← add_smul] at em; exact em
    rw [← hsm, htop]; exact halg hv_eq h11 h22 hu₂w₁ hmul
  exact odd_bideg hm g (show Odd d₁ from hd ▸ hodd₂.neg) hodd₂

/-! ### Explicit Upper-Bound Planners: Geodesic (`n + 1`) and `ℂ`/`ℍ`/`𝕆` (`n ∈ {1, 3, 7}`) -/

private def sSgn {n : ℕ} (s : ℝ) (y : Sph n) : Sph n := if 0 < s then y else negSph n y
private lemma cSgnSph {n : ℕ} {A : Type} [TopologicalSpace A] {fs : A → ℝ} {fy : A → Sph n} (hs
    : Continuous fs) (hy : Continuous fy) (hne : ∀ a, fs a ≠ 0) : Continuous fun a => sSgn (fs a)
    (fy a) := continuous_iff_continuousAt.mpr fun a => if hp : 0 < fs a then
    hy.continuousAt.congr ((hs.continuousAt.eventually (lt_mem_nhds hp)).mono fun _ h => (if_pos
      h).symm)
  else ((negSph n).2.comp hy).continuousAt.congr ((hs.continuousAt.eventually (gt_mem_nhds
    ((not_lt.mp hp).lt_of_ne (hne a)))).mono fun _ h => (if_neg h.not_gt).symm)
private lemma sSgn_even {n : ℕ} {s : ℝ} (y : Sph n) (hs : s ≠ 0) : sSgn (-s) (negSph n y) =
    sSgn s y := by
  dsimp [sSgn]; split_ifs with h1 h2
  exacts [by linarith, rfl, Subtype.ext (neg_neg y.1), absurd (by linarith : s = 0) hs]
private def eDot {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) : ℝ := ∑ i, u i * v i
private lemma eDot_neg {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1))) (y : Sph n) : eDot u (negSph
    n y).1 = -eDot u y.1 := by simp [eDot, negSph, sum_neg_distrib]
private lemma geo_chart {n : ℕ} (fs : C(Sph n × Sph n, ℝ))
    (hodd : ∀ x y, fs (x, negSph n y) = -fs (x, y)) :
    ∃ U : Set (Sph n × SphOrbit n), IsOpen U ∧ (∀ x y, (x, Quotient.mk (sphAntipodal n) y) ∈ U ↔
        fs (x, y) ≠ 0 ∧ x.1 + (sSgn (fs (x, y)) y).1 ≠ 0) ∧ ∃ Hb : U × I → Sph n, Continuous Hb ∧
        ∀ z : U, Hb (z, 0) = z.1.1 ∧ Quotient.mk (sphAntipodal n) (Hb (z, 1)) = z.1.2 := by
  let V : Set (Sph n × Sph n) := {p | fs p ≠ 0 ∧ p.1.1 + (sSgn (fs p) p.2).1 ≠ 0}
  have hVo : IsOpen V := by
    rw [show V = Subtype.val '' {w : {p | fs p ≠ 0} | w.1.1.1 + (sSgn (fs w.1) w.1.2).1 ≠ 0}
      from Set.ext fun _ => ⟨fun h => ⟨⟨_, h.1⟩, h.2, rfl⟩, fun ⟨w, h, e⟩ => e ▸ ⟨w.2, h⟩⟩]
    exact (isOpen_ne.preimage fs.2).isOpenMap_subtype_val _ <| isOpen_ne.preimage <|
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).add
        (continuous_subtype_val.comp (cSgnSph (fs.2.comp continuous_subtype_val)
          (continuous_snd.comp continuous_subtype_val) (·.2)))
  let q (p : Sph n × Sph n) : Sph n × SphOrbit n := (p.1, Quotient.mk (sphAntipodal n) p.2)
  have hqo : IsOpenMap q := IsOpenMap.id.prodMap fun W hW => isOpen_coinduced.mpr <| by
    change IsOpen (Quotient.mk (sphAntipodal n) ⁻¹' (Quotient.mk _ '' W))
    rw [show Quotient.mk (sphAntipodal n) ⁻¹' (Quotient.mk _ '' W) = W ∪ negSph n ⁻¹' W from
      Set.ext fun y => ⟨fun ⟨w, hw, he⟩ =>
        (Quotient.exact (s := sphAntipodal n) he).imp (fun e : w = y => e ▸ hw)
        fun e => by
          change negSph n y ∈ W; rwa [show negSph n y = w from Subtype.ext (by simp [e])],
        fun h => h.elim (⟨y, ·, rfl⟩) (⟨_, ·, sound (.inr rfl)⟩)⟩]
    exact hW.union (hW.preimage (negSph n).2)
  let U := q '' V; let qV (r : V × I) : U × I := (⟨q r.1.1, r.1.1, r.1.2, rfl⟩, r.2)
  have hqVo : IsOpenMap (fun v : V => (⟨q v.1, v.1, v.2, rfl⟩ : U)) := fun W hW => by
    obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.mp hW
    exact isOpen_induced_iff.mpr ⟨q '' (V ∩ W'), hqo _ (hVo.inter hW'), Set.ext fun _ =>
      ⟨fun ⟨p, h, hz⟩ => ⟨⟨p, h.1⟩, h.2, Subtype.ext hz⟩,
       fun ⟨⟨p, hV⟩, hW, hz⟩ => ⟨p, ⟨hV, hW⟩, congr_arg Subtype.val hz⟩⟩⟩
  have hqVI : Topology.IsQuotientMap qV := (hqVo.prodMap .id).isQuotientMap
    ((Continuous.subtype_mk (p := (· ∈ U)) ((continuous_id.prodMap continuous_quot_mk).comp
      continuous_subtype_val) _).prodMap continuous_id)
    fun ⟨⟨_, p, hp, hz⟩, t⟩ => ⟨(⟨p, hp⟩, t), Prod.ext (Subtype.ext hz) rfl⟩
  choose sec hsec using hqVI.surjective
  let H (r : V × I) := sGeo n r.1.1.1 (sSgn (fs r.1.1) r.1.1.2) r.2
  have hHb (r : V × I) : H (sec (qV r)) = H r := by
    rcases hs : sec (qV r) with ⟨⟨⟨x₁, y₁⟩, h₁⟩, t₁⟩; rcases r with ⟨⟨⟨x₂, y₂⟩, h₂⟩, t₂⟩
    have he : qV (⟨(x₁, y₁), h₁⟩, t₁) = qV (⟨(x₂, y₂), h₂⟩, t₂) := hs ▸ hsec _
    cases congr_arg Prod.snd he; cases congr_arg (·.1.1.1) he
    rcases Quotient.exact (s := sphAntipodal n) (congr_arg (·.1.1.2) he) with rfl | rfl
    exacts [rfl, congr_arg (sGeo n _ · _) (by dsimp; rw [hodd, sSgn_even y₂ h₂.1])]
  exact ⟨U, hqo V hVo, fun x y => ⟨fun ⟨⟨_, _⟩, hp, he⟩ => by
      cases congr_arg Prod.fst he
      rcases Quotient.exact (s := sphAntipodal n) (congr_arg Prod.snd he) with rfl | rfl
      · exact hp
      · change fs (x, negSph n y) ≠ 0 ∧ _ at hp; rw [hodd] at hp
        refine ⟨neg_ne_zero.mp hp.1, ?_⟩
        have h2 := hp.2; rwa [sSgn_even y (neg_ne_zero.mp hp.1)] at h2,
      (⟨_, ·, rfl⟩)⟩, fun r => H (sec r),
    hqVI.continuous_iff.mpr ((cSphGeo (by fun_prop) (cSgnSph (by fun_prop) (by fun_prop)
      (·.1.2.1)) (by fun_prop) (·.2.2.1) (·.2.2.2) (·.1.2.2)).congr fun r => (hHb r).symm),
    fun ⟨_, p, hp, rfl⟩ => ⟨(hHb (⟨p, hp⟩, 0)).trans (sGeo_ends n _ _).1,
      (congr_arg _ ((hHb (⟨p, hp⟩, 1)).trans (sGeo_ends n _ _).2)).trans
        (by dsimp only [sSgn]; split_ifs; exacts [rfl, sound (.inr rfl)])⟩⟩
private lemma sgn_ne0 {n : ℕ} (x y : Sph n) {s : ℝ} (hs : s ≠ 0) (h : 0 ≤ s * eDot x.1 y.1) :
    x.1 + (sSgn s y).1 ≠ 0 := fun h0 => by
  have he := (congr_arg (eDot x.1) h0).symm.trans
    (show eDot x.1 (x.1 + (sSgn s y).1) = 1 + eDot x.1 (sSgn s y).1 by
      simp [eDot, mul_add, sum_add_distrib, ← sq, sph_sq])
  rw [show eDot x.1 0 = 0 by simp [eDot]] at he
  dsimp only [sSgn] at he; split_ifs at he with hp
  · nlinarith
  · rw [eDot_neg] at he; nlinarith [lt_of_le_of_ne (not_lt.mp hp) hs]
private lemma hasPlanner_succ (n : ℕ) : HasPlannerPriv n (n + 1) := by
  obtain ⟨U₀, o₀, m₀, H₀, c₀, e₀⟩ := geo_chart ⟨fun p => eDot p.1.1 p.2.1,
    by unfold eDot; fun_prop⟩ fun _ _ => eDot_neg _ _
  choose Us os ms Hs cs es using fun j : Fin (n + 1) =>
    geo_chart ⟨fun p => p.2.1 j, by fun_prop⟩ fun _ _ => rfl
  refine ⟨Fin.cases U₀ Us, fun ⟨x, qy⟩ => inductionOn qy fun y => ?_,
    Fin.cases ⟨o₀, H₀, c₀, e₀⟩ fun j => ⟨os j, Hs j, cs j, es j⟩⟩
  by_cases hd : eDot x.1 y.1 ≠ 0
  · exact ⟨0, (m₀ x y).mpr ⟨hd, sgn_ne0 x y hd (mul_self_nonneg _)⟩⟩
  obtain ⟨j, hj⟩ := not_forall.mp fun h : ∀ j, y.1 j = 0 => by simpa [h] using sph_sq y
  exact ⟨j.succ, (ms j x y).mpr ⟨hj, sgn_ne0 x y hj (by simp [not_not.mp hd])⟩⟩
private lemma hasPlanner_special {n : ℕ} (hn : n = 1 ∨ n = 3 ∨ n = 7) : HasPlannerPriv n n := by
  let lin : Bool × Bool × Bool → Bool × Bool × Bool → Bool
    | (a₂, a₁, a₀), (b₂, b₁, b₀) =>
      (a₀ && (b₀ ^^ b₁ ^^ b₂)) ^^ (a₁ && (b₁ ^^ b₂)) ^^ (a₂ && b₂) ^^ (a₀ && a₁ && b₂) ^^ (a₀ && a₂
        && b₁) ^^ (a₁ && a₂ && b₀)
  let bx (u v : Bool × Bool × Bool) : Bool × Bool × Bool :=
    (u.1 ^^ v.1, u.2.1 ^^ v.2.1, u.2.2 ^^ v.2.2)
  have hlin (a c d) : lin a (bx c d) = (lin a c ^^ lin a d) := by
    rcases a with ⟨_ | _, _ | _, _ | _⟩ <;> rcases c with ⟨_ | _, _ | _, _ | _⟩ <;>
      rcases d with ⟨_ | _, _ | _, _ | _⟩ <;> rfl
  have hanti (a b) : (a == b || (lin a (bx a b) ^^ lin b (bx a b))) = true := by
    rcases a with ⟨_ | _, _ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _, _ | _⟩ <;> rfl
  let bt (k : ℕ) : Bool × Bool × Bool := (k.testBit 2, k.testBit 1, k.testBit 0)
  let sgn (i l : ℕ) : ℝ := cond ((bt i != (false, false, false)) ^^ lin (bt i) (bt l)) (-1) 1
  have hbt (i l) : bt (i ^^^ l) = bx (bt i) (bt l) :=
    Prod.ext (Nat.testBit_xor ..) (Prod.ext (Nat.testBit_xor ..) (Nat.testBit_xor ..))
  have hs2 (i l) : sgn i l ^ 2 = 1 := by dsimp only [sgn]; cases ((bt i != _) ^^ _) <;> norm_num
  have hlt : ∀ i l : Fin (n + 1), i.1 ^^^ l.1 < n + 1 := fun i l => by
    rcases hn with rfl | rfl | rfl
    exacts [Nat.xor_lt_two_pow (n := 1) i.2 l.2, Nat.xor_lt_two_pow (n := 2) i.2 l.2,
      Nat.xor_lt_two_pow (n := 3) i.2 l.2]
  let xp (d : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
    have hinv (l : Fin (n + 1)) : (⟨d.1 ^^^ (d.1 ^^^ l.1), hlt d ⟨_, hlt d l⟩⟩ : Fin (n + 1)) = l :=
      Fin.ext (by dsimp; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor])
    ⟨fun l => ⟨d.1 ^^^ l.1, hlt d l⟩, fun l => ⟨d.1 ^^^ l.1, hlt d l⟩, hinv, hinv⟩
  let E (i : Fin (n + 1)) : C(Sph n, Sph n) :=
    ⟨fun x => sMk (fun l => sgn i.1 l.1 * x.1 (xp i l)) (by
        simp_rw [mul_pow, hs2, one_mul]
        exact (Equiv.sum_comp (xp i) (x.1 · ^ 2)).trans (sph_sq x)),
     (cEucMk fun _ => by fun_prop).subtype_mk _⟩
  have hE0 (x) : E 0 x = x := sExt fun l => by
    change sgn 0 l.1 * x.1 ⟨0 ^^^ l.1, _⟩ = x.1 l; have h0 : sgn 0 l.1 = 1 := rfl
    simp [h0, Nat.zero_xor]
  have horth (i j x) : eDot (E i x).1 (E j x).1 = if i = j then 1 else 0 := by
    by_cases hij : i = j; · subst hij; simpa [eDot, ← sq] using sph_sq (E i x)
    rw [if_neg hij]; set S : ℝ := eDot (E i x).1 (E j x).1
    let d : Fin (n + 1) := ⟨i.1 ^^^ j.1, hlt i j⟩
    have hne : bt i.1 ≠ bt j.1 := fun e => hij <| Fin.ext <| Nat.eq_of_testBit_eq fun
      | 0 => congr_arg (·.2.2) e | 1 => congr_arg (·.2.1) e | 2 => congr_arg (·.1) e
      | m + 3 => by
        have : i.1 < 8 ∧ j.1 < 8 := by rcases hn with rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
        have : 8 ≤ 2 ^ (m + 3) := Nat.pow_add 2 m 3 ▸ Nat.le_mul_of_pos_left 8 m.two_pow_pos
        rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
    have hss (l : Fin (n + 1)) : sgn i.1 (d.1 ^^^ l.1) * sgn j.1 (d.1 ^^^ l.1) =
        -(sgn i.1 l.1 * sgn j.1 l.1) := by
      have ha := (Bool.or_eq_true _ _).mp (hanti (bt i.1) (bt j.1))
      have cm (u v) : cond u (-1 : ℝ) 1 * cond v (-1) 1 = cond (u ^^ v) (-1) 1 := by
        cases u <;> cases v <;> norm_num
      have hx4 (u₁ u₂ v₁ v₂ w₁ w₂ : Bool) : ((u₁ ^^ (v₁ ^^ w₁)) ^^ (u₂ ^^ (v₂ ^^ w₂))) =
          (((u₁ ^^ v₁) ^^ (u₂ ^^ v₂)) ^^ (w₁ ^^ w₂)) := by
        cases u₁ <;> cases u₂ <;> cases v₁ <;> cases v₂ <;> cases w₁ <;> cases w₂ <;> rfl
      have ct (q) : cond (q ^^ true) (-1 : ℝ) 1 = -cond q (-1) 1 := by cases q <;> norm_num
      dsimp only [sgn]; rw [cm, cm, show d.1 ^^^ l.1 = l.1 ^^^ d.1 from Nat.xor_comm .., hbt,
        hlin (bt i.1), hlin (bt j.1), hx4, show bt d.1 = bx (bt i.1) (bt j.1) from hbt ..,
        ha.resolve_left (beq_iff_eq.not.mpr hne)]; exact ct _
    suffices S + S = 0 by linarith
    change (∑ l, (E i x).1 l * (E j x).1 l) + ∑ l, (E i x).1 l * (E j x).1 l = 0
    conv_lhs => arg 1; rw [← Equiv.sum_comp (xp d) fun l => (E i x).1 l * (E j x).1 l]
    rw [← sum_add_distrib]
    refine sum_eq_zero fun l _ => ?_
    have hx (a b : Fin (n + 1)) : xp a (xp ⟨a.1 ^^^ b.1, hlt a b⟩ l) = xp b l := Fin.ext <| by
      change a.1 ^^^ ((a.1 ^^^ b.1) ^^^ l.1) = b.1 ^^^ l.1; rw [← Nat.xor_assoc, ← Nat.xor_assoc,
        Nat.xor_self,
        Nat.zero_xor]
    have hj : xp j (xp d l) = xp i l := (congr_arg (fun c => xp j (xp c l))
      (Fin.ext (Nat.xor_comm ..) : d = ⟨j.1 ^^^ i.1, hlt j i⟩)).trans (hx j i)
    change sgn i.1 (d.1 ^^^ l.1) * x.1 (xp i (xp d l)) *
        (sgn j.1 (d.1 ^^^ l.1) * x.1 (xp j (xp d l))) +
        sgn i.1 l.1 * x.1 (xp i l) * (sgn j.1 l.1 * x.1 (xp j l)) = 0
    rw [hx i j, hj]; linear_combination x.1 (xp i l) * x.1 (xp j l) * hss l
  choose U hUo hUm H hHc hHe using fun i => geo_chart
    ⟨fun p => eDot (E i p.1).1 p.2.1, by unfold eDot; fun_prop⟩ fun _ _ => eDot_neg _ _
  refine ⟨U, fun ⟨x, qy⟩ => inductionOn qy fun y => not_not.mp fun hall => ?_,
    fun i => ⟨hUo i, H i, hHc i, hHe i⟩⟩
  have hE0' : eDot (E 0 x).1 y.1 = eDot x.1 y.1 := by rw [hE0]
  have hd0 : eDot x.1 y.1 = 0 := not_not.mp fun h' => hall ⟨0, (hUm 0 x y).mpr
    ⟨by change eDot (E 0 x).1 y.1 ≠ 0; rwa [hE0'],
     sgn_ne0 x y (by change eDot (E 0 x).1 y.1 ≠ 0; rwa [hE0'])
       (by change 0 ≤ eDot (E 0 x).1 y.1 * _; rw [hE0']; exact mul_self_nonneg _)⟩⟩
  have h0 (i) : eDot (E i x).1 y.1 = 0 := not_not.mp fun h => hall ⟨i, (hUm i x y).mpr
    ⟨h, sgn_ne0 x y h (by rw [hd0, mul_zero])⟩⟩
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j => (E i x).1 j
  have hy := congr_arg M.transpose.mulVec (funext h0 : M.mulVec (y.1 ·) = 0)
  rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mpr (Matrix.ext (horth · · x) : M * M.transpose = 1),
    Matrix.one_mulVec,
    Matrix.mulVec_zero] at hy
  simpa [congr_fun hy] using sph_sq y
private lemma hasPlanner_self_iff_priv {n : ℕ} (hn : 1 ≤ n) : HasPlannerPriv n n ↔ n = 1 ∨ n = 3 ∨ n
    = 7 :=
  ⟨fun hp => by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact (no_plan_even (by omega) hp).elim
    · have := plan_odd_imp (m := m + 1) (by omega) (by convert hp using 1 <;> omega); omega,
   hasPlanner_special⟩

end

/-! ## Public Canonical Theorems and Exact Problem Interface -/

end Arxiv210207249
@[expose] public section

namespace Arxiv210207249

section
open scoped unitInterval

/-- The unit `n`-sphere in `(n + 1)`-dimensional real Euclidean space. -/
abbrev Sphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The antipodal orbit equivalence relation on `Sphere n`. -/
def antipodal (n : ℕ) : Setoid (Sphere n) where
  r x y := x.val = y.val ∨ x.val = -y.val
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := fun h => h.elim (fun e => Or.inl e.symm)
      fun e => Or.inr (neg_eq_iff_eq_neg.mp e.symm)
    trans := fun h₁ h₂ => h₁.elim
      (fun e₁ => h₂.elim (fun e₂ => Or.inl (e₁.trans e₂)) fun e₂ => Or.inr (e₁.trans e₂))
      (fun e₁ => h₂.elim (fun e₂ => Or.inr (e₁.trans (congr_arg Neg.neg e₂)))
        fun e₂ => Or.inl (e₁.trans ((congr_arg Neg.neg e₂).trans (neg_neg _))))
  }

/-- The antipodal orbit space (real projective space) `S^n / {±1}`. -/
abbrev Orbit (n : ℕ) := Quotient (antipodal n)

/-- Existence of an `(r + 1)`-set open effectual motion planner on `Sphere n`. -/
def HasPlanner (n r : ℕ) : Prop :=
  ∃ U : Fin (r + 1) → Set (Sphere n × Orbit n),
    (∀ z : Sphere n × Orbit n, ∃ i, z ∈ U i) ∧
      ∀ i, IsOpen (U i) ∧
        ∃ H : (U i × I) → Sphere n, Continuous H ∧
          ∀ z : U i,
            H (z, 0) = z.val.1 ∧ Quotient.mk (antipodal n) (H (z, 1)) = z.val.2

/-- A sphere `S^n` (`n ≥ 1`) admits an `(n + 1)`-set effectual motion planner (reduced
effectual topological complexity `n`) if and only if `n ∈ {1, 3, 7}`. -/
theorem hasPlanner_self_iff (n : ℕ) (hn : 1 ≤ n) :
    HasPlanner n n ↔ n = 1 ∨ n = 3 ∨ n = 7 :=
by
  have hs : antipodal n = sphAntipodal n :=
    Setoid.ext fun x y =>
      or_congr Subtype.ext_iff.symm (@Subtype.ext_iff _ _ x (negSph n y)).symm
  have he : HasPlanner n n ↔ HasPlannerPriv n n := by
    unfold HasPlanner HasPlannerPriv Orbit SphOrbit Sphere Sph; rw [hs]
  exact he.trans (hasPlanner_self_iff_priv hn)

/-- Positive resolution of the conjecture of Cadavid-Aguilar, Gonzalez, Gutierrez, and
Ipanaque-Zapata (2021/2024): for every `n ≥ 1`, the reduced effectual topological complexity
of the antipodal sphere `S^n` equals `n` if `n ∈ {1, 3, 7}` and `n + 1` otherwise. -/
theorem arxiv_2102_07249 :
    ∀ n : ℕ, 1 ≤ n →
      IsLeast {r : ℕ | HasPlanner n r}
        (n + if n = 1 ∨ n = 3 ∨ n = 7 then 0 else 1) :=
fun n hn => by
  have hs : antipodal n = sphAntipodal n :=
    Setoid.ext fun x y =>
      or_congr Subtype.ext_iff.symm (@Subtype.ext_iff _ _ x (negSph n y)).symm
  have he : ∀ r, HasPlanner n r ↔ HasPlannerPriv n r := fun r => by
    unfold HasPlanner HasPlannerPriv Orbit SphOrbit Sphere Sph; rw [hs]
  split_ifs with h
  · exact ⟨(he n).mpr (hasPlanner_special h), fun r hr => le_of_hasPlanner ((he r).mp hr)⟩
  · exact ⟨(he (n + 1)).mpr (hasPlanner_succ n), fun r hr => Nat.succ_le_of_lt
      ((le_of_hasPlanner ((he r).mp hr)).lt_of_ne
        fun e => h ((hasPlanner_self_iff_priv hn).mp (e ▸ (he r).mp hr)))⟩

end

end Arxiv210207249

end
