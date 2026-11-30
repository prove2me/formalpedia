-- Prove2me | Theorems.hex_52.hex_07.Thm_GlobalTheory_l2_opNorm_map_star
-- name    : GlobalTheory.l2_opNorm_map_star
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:12:35.3145+00:00
-- url     : https://prove2.me/theorems/5207f5e2-92f2-49b6-99c9-6f389f0c3178
-- title:
--   Global Theory: l2 op Norm map star
-- statement:
--   The Global Theory construction uses the l2 op Norm map star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L66-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L66-L85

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
omit [DecidableEq m]

theorem GlobalTheory.l2_opNorm_map_star (A : Matrix m n ℂ) : ‖A.map star‖ = ‖A‖ := by sorry
