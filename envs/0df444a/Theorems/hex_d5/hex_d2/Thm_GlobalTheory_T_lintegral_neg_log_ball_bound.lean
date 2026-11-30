-- Prove2me | Theorems.hex_d5.hex_d2.Thm_GlobalTheory_T_lintegral_neg_log_ball_bound
-- name    : GlobalTheory.T.lintegral_neg_log_ball_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:58:58.281135+00:00
-- url     : https://prove2.me/theorems/d5d2932f-6b4c-59dc-9741-8b3020c53945
-- title:
--   T: lintegral neg log ball bound
-- statement:
--   The T construction uses the lintegral neg log ball bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralNegLogBallBoundStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralNegLogBallBoundStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b3.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNegLogBallBound
import Mathlib
import Definitions.hex_f5.hex_ca.Def_ReciprocityTheory_L2DbarEstimates_IsLocalHomeomorph
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNegLogBallBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lintegral_neg_log_ball_bound : ∀ {d : ℕ} (a : ReciprocityTheory.L2DbarEstimates.V d) (r : ℝ) (i : Fin d), 0 < r → r ≤ 1 → ∫⁻ w in Metric.ball a r, ENNReal.ofReal (max 0 (-Real.log (‖w i‖ ^ 2))) ≤ ENNReal.ofReal ((Real.pi * r ^ 2) ^ d * (1 - 2 * Real.log (r ^ 2))) := by sorry
