-- Prove2me | Theorems.hex_93.hex_fb.Thm_GlobalTheory_posDef_submatrix_diagonal_add
-- name    : GlobalTheory.posDef_submatrix_diagonal_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:12:41.986015+00:00
-- url     : https://prove2.me/theorems/93fb66d3-55e7-42ce-9854-2e1a734a0f21
-- title:
--   Global Theory: pos Def submatrix diagonal add
-- statement:
--   The Global Theory construction uses the pos Def submatrix diagonal add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L261-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L261-L268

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
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem GlobalTheory.posDef_submatrix_diagonal_add {j : n → ℂ} {E : Matrix n n ℂ} (hE : E.IsHermitian)
    (hE1 : ‖E‖ < 1) {e : m → n} (he : Function.Injective e) (hj : ∀ a, j (e a) = 1) :
    ((diagonal j + E).submatrix e e).PosDef := by sorry
