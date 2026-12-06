-- Prove2me | Theorems.hex_7c.hex_ef.Thm_Formalism_L2_SG_RealObj_EnergyFinal_BM_stepIntG_holds
-- name    : Formalism.L2.SG.RealObj.EnergyFinal.BM.stepIntG_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:29:48.69951+00:00
-- url     : https://prove2.me/theorems/7cef2182-b0f2-5edd-a7b8-1aeaaaa613c5
-- title:
--   BM: step Int G holds
-- statement:
--   The BM construction uses the step Int G holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/EFinal.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/EFinal.lean#L15-L17

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_e3.hex_f0.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_WeilPairJ
import Definitions.hex_d8.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyFinal
import Definitions.hex_87.hex_4a.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_EFinal
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d4.hex_50.Thm_Formalism_L2_SG_RealObj_EnergyFinal_stepIntG_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
open scoped InnerProductSpace ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyFinal
open Formalism.L2.SG.RealObj.EnergyFinal.BM

theorem Formalism.L2.SG.RealObj.EnergyFinal.BM.stepIntG_holds (hI : CompanionTheory.Lime.BM.Inputs2) : Formalism.L2.SG.RealObj.EnergyInt.StepIntG := by sorry
