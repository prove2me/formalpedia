-- Prove2me | Theorems.hex_c0.hex_14.Thm_GlobalTheory_gram_exp_submatrix_logDet_and_signature
-- name    : GlobalTheory.gram_exp_submatrix_logDet_and_signature
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:17:59.585076+00:00
-- url     : https://prove2.me/theorems/c014feeb-ea22-52c2-b6ec-ab380199b608
-- title:
--   Global Theory: gram exp submatrix log Det and signature
-- statement:
--   The Global Theory construction uses the gram exp submatrix log Det and signature property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L592-L618
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L592-L618

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory
open NormedSpace
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem GlobalTheory.gram_exp_submatrix_logDet_and_signature {j : n → ℂ} (hj : ∀ k, j k = 1 ∨ j k = -1)
    {u : Matrix n n ℂ} (hu0 : ∀ k, u k k = 0) {ρ : ℝ} (hu : ‖u‖ ≤ ρ) (hρ : ρ ≤ 1 / 10)
    {e : m → n} (he : Function.Injective e) {B : Matrix m m ℂ}
    (hB : B = ((exp u)ᵀ * diagonal j * (exp u).map star).submatrix e e) :
    B.det ≠ 0 ∧ |Real.log ‖B.det‖| ≤ 11 * Fintype.card n * ρ ^ 2 ∧
    IsGreatest {d : ℕ | ∃ W : Submodule ℂ (m → ℂ), Module.finrank ℂ W = d ∧
        ∀ x ∈ W, x ≠ 0 → 0 < (x ⬝ᵥ B *ᵥ star x).re}
      (Finset.univ.filter fun a => j (e a) = 1).card ∧
    IsGreatest {d : ℕ | ∃ W : Submodule ℂ (m → ℂ), Module.finrank ℂ W = d ∧
        ∀ x ∈ W, x ≠ 0 → (x ⬝ᵥ B *ᵥ star x).re < 0}
      (Finset.univ.filter fun a => j (e a) = -1).card ∧
    (∃ hH : B.IsHermitian,
      (Finset.univ.filter fun a => 0 < hH.eigenvalues a).card =
        (Finset.univ.filter fun a => j (e a) = 1).card ∧
      (Finset.univ.filter fun a => hH.eigenvalues a < 0).card =
        (Finset.univ.filter fun a => j (e a) = -1).card) ∧
    ((∀ a, j (e a) = 1) → B.PosDef) ∧ ((∀ a, j (e a) = -1) → (-B).PosDef) := by sorry
