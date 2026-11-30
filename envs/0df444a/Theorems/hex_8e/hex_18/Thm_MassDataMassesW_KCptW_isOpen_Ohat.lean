-- Prove2me | Theorems.hex_8e.hex_18.Thm_MassDataMassesW_KCptW_isOpen_Ohat
-- name    : MassDataMassesW.KCptW.isOpen_Ohat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:54:01.064125+00:00
-- url     : https://prove2.me/theorems/8e18a655-dfb9-55a7-877e-3269fe068832
-- title:
--   KCpt W: is Open Ohat
-- statement:
--   The KCpt W construction uses the is Open Ohat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/IsCompactOhat.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/IsCompactOhat.lean#L18-L23

import Definitions.hex_17.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_LatHat
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_3d.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_IsCompactOhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW MassDataMassesW.KCptW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures MeasureTheory NumberField IsDedekindDomain
  Topology PI.AdicCompletionValuation MassDataLevelSSteps.LatTop MassDataLevelSSteps Matrix
variable (F : Type) [Field F] [NumberField F]

theorem MassDataMassesW.KCptW.isOpen_Ohat : IsOpen (Ohat F) := by sorry
