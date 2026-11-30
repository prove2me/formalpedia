-- Prove2me | Theorems.hex_61.hex_c3.Thm_PI_SqPairLocal_Mdl_sigO_sigO
-- name    : PI.SqPairLocal.Mdl.sigO_sigO
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:17:16.881966+00:00
-- url     : https://prove2.me/theorems/61c351df-7537-4e41-bdba-f1d06a90b010
-- title:
--   Mdl: sig O sig O
-- statement:
--   The Mdl construction uses the sig O sig O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SquarePairLocal/DetectIdeal.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SquarePairLocal/DetectIdeal.lean#L69-L71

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
open PI PI.SqPairLocal PI.SqPairLocal.Mdl
open PI.SqPairLocal Formalism.BasicNotions.Examples₂
variable {E : Type} [Field E] [NumberField E] [StarRing E] (v : HeightOneSpectrum (𝓞 E))
variable (hv : v.asIdeal.comap (cj E) = v.asIdeal)

theorem PI.SqPairLocal.Mdl.sigO_sigO (x : v.adicCompletionIntegers E) : sigO v hv (sigO v hv x) = x := by sorry
