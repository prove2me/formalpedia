-- Prove2me | Theorems.hex_af.hex_af.Thm_PI_SqPairLocal_modelEx_of
-- name    : PI.SqPairLocal.modelEx_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:46:24.455556+00:00
-- url     : https://prove2.me/theorems/afaf8037-9f34-412d-8b9e-a2f109513dda
-- title:
--   Sq Pair Local: model Ex of
-- statement:
--   The Sq Pair Local construction uses the model Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SquarePairLocal/DetectIdeal.lean#L147-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SquarePairLocal/DetectIdeal.lean#L147-L147

import Definitions.hex_d7.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_PowerSeriesExpansionImageDenseWithDenominator
import Definitions.hex_b6.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_DetectIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum WithZero IsLocalRing Topology Filter
open PI PI.SqPairLocal

theorem PI.SqPairLocal.modelEx_of (hF : FixedDVR) (hU : RealUnif) : ModelEx := by sorry
