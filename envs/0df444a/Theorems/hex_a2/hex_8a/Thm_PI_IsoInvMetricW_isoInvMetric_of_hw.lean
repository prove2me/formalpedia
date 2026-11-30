-- Prove2me | Theorems.hex_a2.hex_8a.Thm_PI_IsoInvMetricW_isoInvMetric_of_hw
-- name    : PI.IsoInvMetricW.isoInvMetric_of_hw
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T08:09:44.567378+00:00
-- url     : https://prove2.me/theorems/a28af1da-4cd7-5fb8-a94b-3c82d188c997
-- title:
--   Iso Inv Metric W: iso Inv Metric of hw
-- statement:
--   The Iso Inv Metric W construction uses the iso Inv Metric of hw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InvariantMetricIsometry/IsoInvMetricOfHw.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InvariantMetricIsometry/IsoInvMetricOfHw.lean#L9-L11

import Mathlib
import Definitions.hex_54.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantMetricIsometry_SymmetricMeasureL2NormEqResolutionL2
import Definitions.hex_62.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantMetricIsometry_HvScalar
import Definitions.hex_13.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantMetricIsometry_QuotientRank
import Definitions.hex_c0.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantMetricIsometry_HermitianVectorMap
import Definitions.hex_88.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantMetricIsometry_IsoInvMetricOfHw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.IsoInvMetricW

theorem PI.IsoInvMetricW.isoInvMetric_of_hw (hW : HW) : PI.IsoInvMetric.IsoInvMetric := by sorry
