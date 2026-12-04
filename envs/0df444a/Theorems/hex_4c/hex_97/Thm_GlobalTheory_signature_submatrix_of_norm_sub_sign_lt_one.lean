-- Prove2me | Theorems.hex_4c.hex_97.Thm_GlobalTheory_signature_submatrix_of_norm_sub_sign_lt_one
-- name    : GlobalTheory.signature_submatrix_of_norm_sub_sign_lt_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:18:00.537937+00:00
-- url     : https://prove2.me/theorems/4c974b78-4e1c-4792-802a-85273c17ee4e
-- title:
--   Global Theory: signature submatrix of norm sub sign lt one
-- statement:
--   The Global Theory construction uses the signature submatrix of norm sub sign lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L562-L590
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L562-L590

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

theorem GlobalTheory.signature_submatrix_of_norm_sub_sign_lt_one {j : n → ℂ} (hj : ∀ k, j k = 1 ∨ j k = -1)
    {G : Matrix n n ℂ} (hG : G.IsHermitian) (h : ‖G - diagonal j‖ < 1)
    {e : m → n} (he : Function.Injective e) :
    IsGreatest {d : ℕ | ∃ W : Submodule ℂ (m → ℂ), Module.finrank ℂ W = d ∧
        ∀ x ∈ W, x ≠ 0 → 0 < (x ⬝ᵥ G.submatrix e e *ᵥ star x).re}
      (Finset.univ.filter fun a => j (e a) = 1).card ∧
    IsGreatest {d : ℕ | ∃ W : Submodule ℂ (m → ℂ), Module.finrank ℂ W = d ∧
        ∀ x ∈ W, x ≠ 0 → (x ⬝ᵥ G.submatrix e e *ᵥ star x).re < 0}
      (Finset.univ.filter fun a => j (e a) = -1).card ∧
    (Finset.univ.filter fun a => 0 < (hG.submatrix e).eigenvalues a).card =
      (Finset.univ.filter fun a => j (e a) = 1).card ∧
    (Finset.univ.filter fun a => (hG.submatrix e).eigenvalues a < 0).card =
      (Finset.univ.filter fun a => j (e a) = -1).card ∧
    ((∀ a, j (e a) = 1) → (G.submatrix e e).PosDef) ∧
    ((∀ a, j (e a) = -1) → (-G.submatrix e e).PosDef) := by sorry
