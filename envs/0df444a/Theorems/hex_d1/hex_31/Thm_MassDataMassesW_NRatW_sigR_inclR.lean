-- Prove2me | Theorems.hex_d1.hex_31.Thm_MassDataMassesW_NRatW_sigR_inclR
-- name    : MassDataMassesW.NRatW.sigR_inclR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:05:27.780349+00:00
-- url     : https://prove2.me/theorems/d1314c3d-8311-48f6-8cec-0badeb8e4c39
-- title:
--   NRat W: sig R incl R
-- statement:
--   The NRat W construction uses the sig R incl R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/SumKfMulZREqZero.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/SumKfMulZREqZero.lean#L66-L71

import Definitions.hex_c9.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MapSubOneMulVec
import Definitions.hex_a6.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MeasurePrjFPreimage
import Definitions.hex_84.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SumKfMulZREqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Matrix NumberField
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
open MassDataMassesW MassDataMassesW.NRatW
variable {D : D7} (X : HidaSetting D)

theorem MassDataMassesW.NRatW.sigR_inclR (x : X.B.I.E) :
    sigR (AF X.B.I.F) X.B.I.cm.sig (inclR (AF X.B.I.F) x) = inclR (AF X.B.I.F) (X.B.I.cm.sig x) := by sorry
