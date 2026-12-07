-- Prove2me | Theorems.hex_50.hex_d3.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_BM_stepConvG_jsz
-- name    : Formalism.L2.SG.RealObj.EnergyConvJ.BM.stepConvG_jsz
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:39:08.651489+00:00
-- url     : https://prove2.me/theorems/50d3738a-7479-591f-98bb-aaac8d543093
-- title:
--   BM: step Conv G jsz
-- statement:
--   The BM construction uses the step Conv G jsz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/RealObjInInfinityXJsz.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/RealObjInInfinityXJsz.lean#L14-L15

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_f6.hex_d0.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_LocQuad1GHolds
import Definitions.hex_fe.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyJSZ
import Definitions.hex_7d.hex_6c.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_RealObjInInfinityXJsz
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2c.hex_bf.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_stepConvG_jsz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyConvJ
open Formalism.L2.SG.RealObj.EnergyConvJ.BM

theorem Formalism.L2.SG.RealObj.EnergyConvJ.BM.stepConvG_jsz (hJ : CompanionTheory.Lime.BM.UniqGap) : Formalism.L2.S.Pv.ConvG.StepConvG := by sorry
