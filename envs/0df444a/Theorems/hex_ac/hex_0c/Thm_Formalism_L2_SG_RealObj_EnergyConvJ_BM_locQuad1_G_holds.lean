-- Prove2me | Theorems.hex_ac.hex_0c.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_BM_locQuad1_G_holds
-- name    : Formalism.L2.SG.RealObj.EnergyConvJ.BM.locQuad1_G_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:37:44.464329+00:00
-- url     : https://prove2.me/theorems/ac0ce36d-094c-5b78-838d-c045c04f4c78
-- title:
--   BM: loc Quad1 G holds
-- statement:
--   The BM construction uses the loc Quad1 G holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/LocQuad1GHolds.lean#L19-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/LocQuad1GHolds.lean#L19-L126

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_ef.hex_22.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_EClose
import Definitions.hex_b3.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocQuad1GHolds
import Definitions.hex_f6.hex_d0.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_LocQuad1GHolds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_6a.hex_96.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_locQuad1_G_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.S.Pv.ConvG
open scoped InnerProductSpace ENNReal Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyConvJ
open Formalism.L2.SG.RealObj.EnergyConvJ.BM
variable {D : D7}
set_option maxHeartbeats 800000

theorem Formalism.L2.SG.RealObj.EnergyConvJ.BM.locQuad1_G_holds (hI : CompanionTheory.Lime.BM.Inputs2) : LocQuad1_G := by sorry
