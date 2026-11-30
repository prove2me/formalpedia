-- Prove2me | Theorems.hex_c2.hex_30.Thm_PI_IsoInvMetricW_metric_diagonal
-- name    : PI.IsoInvMetricW.metric_diagonal
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:46:44.991555+00:00
-- url     : https://prove2.me/theorems/c2300813-9a30-4752-95f0-7088bc11dd82
-- title:
--   Iso Inv Metric W: metric diagonal
-- statement:
--   The Iso Inv Metric W construction uses the metric diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InvariantMetricIsometry/OeEqOfRangeSub.lean#L28-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InvariantMetricIsometry/OeEqOfRangeSub.lean#L28-L53

import Mathlib
import Definitions.hex_52.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantMetricIsometry_ColChoiceFintype
import Definitions.hex_4d.hex_c9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantMetricIsometry_OeEqOfRangeSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Classical
open PI PI.IsoInvMetricW
open PI.IsoInvMetric

theorem PI.IsoInvMetricW.metric_diagonal : EDiag := by sorry
