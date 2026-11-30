-- Prove2me | Theorems.hex_79.hex_be.Thm_P2M_RH_PI_OmLocU_unif_int_d5189064bcea3ec8
-- name    : P2M_RH_PI_OmLocU_unif_int_d5189064bcea3ec8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:00:16.851422+00:00
-- url     : https://prove2.me/theorems/79be59ec-05f1-5c0f-ae52-cd521fec5533
-- title:
--   P2 M RH PI Om Loc U unif int d5189064bcea3ec8: P2 M RH PI Om Loc U unif int d5189064bcea3ec8
-- statement:
--   The P2 M RH PI Om Loc U unif int d5189064bcea3ec8 construction uses the P2 M RH PI Om Loc U unif int d5189064bcea3ec8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/PairHermZeroRight.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/PairHermZeroRight.lean#L68-L70

import Mathlib
import Definitions.hex_26.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OmAtComplZero
import Definitions.hex_5a.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_VolSqMulIndex
import Definitions.hex_2b.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHL
import Definitions.hex_36.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ExistsUnifFv
import Definitions.hex_1e.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_PairHermZeroRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory PI.VolStabSW
  PI.VolStabSW.SdUniqW PI.VolStabSW.LatFactsW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))

theorem P2M_RH_PI_OmLocU_unif_int_d5189064bcea3ec8 {ϖ : Fv F v} (h : IsUnif v ϖ) : ϖ ∈ v.adicCompletionIntegers F := by sorry

alias «PI».«OmLocU».«unif_int» := P2M_RH_PI_OmLocU_unif_int_d5189064bcea3ec8
