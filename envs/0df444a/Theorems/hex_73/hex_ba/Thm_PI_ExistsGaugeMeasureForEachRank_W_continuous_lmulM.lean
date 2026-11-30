-- Prove2me | Theorems.hex_73.hex_ba.Thm_PI_ExistsGaugeMeasureForEachRank_W_continuous_lmulM
-- name    : PI.ExistsGaugeMeasureForEachRank.W.continuous_lmulM
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T08:25:42.6228+00:00
-- url     : https://prove2.me/theorems/73ba8cce-753f-5b5b-9592-deb77107db28
-- title:
--   W: continuous lmul M
-- statement:
--   The W construction uses the continuous lmul M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CircleGaugeAction/ContinuousLmulM.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CircleGaugeAction/ContinuousLmulM.lean#L47-L51

import Mathlib
import Definitions.hex_97.hex_76.Def_Formalism_PeriodIntegrals_ExistsGaugeMeasureForEachRank
import Definitions.hex_21.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CircleGaugeAction_DglApplyOff
import Definitions.hex_11.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CircleGaugeAction_OfRealCoordsSmulCenterCoord
import Definitions.hex_dc.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CircleGaugeAction_ContinuousLmulM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Topology Set Real
open scoped ENNReal
open PI PI.ExistsGaugeMeasureForEachRank PI.ExistsGaugeMeasureForEachRank.W
variable {r : ℕ}

theorem PI.ExistsGaugeMeasureForEachRank.W.continuous_lmulM (a : Mat 0 r) : Continuous (lmulM (k := 0) (r := r) a) := by sorry
