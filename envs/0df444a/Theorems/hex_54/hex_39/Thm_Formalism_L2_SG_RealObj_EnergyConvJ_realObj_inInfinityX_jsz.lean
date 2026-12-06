-- Prove2me | Theorems.hex_54.hex_39.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_realObj_inInfinityX_jsz
-- name    : Formalism.L2.SG.RealObj.EnergyConvJ.realObj_inInfinityX_jsz
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:06:33.534475+00:00
-- url     : https://prove2.me/theorems/543915d0-b9ba-5a3b-b265-ef0a634c5e81
-- title:
--   Energy Conv J: real Obj in Infinity X jsz
-- statement:
--   The Energy Conv J construction uses the real Obj in Infinity X jsz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/EnergyJSZ.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/EnergyJSZ.lean#L28-L31

import Mathlib
import Definitions.hex_b3.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocQuad1GHolds
import Definitions.hex_54.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealObjInInfinityXOfG
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DoubleCosetBesselBoundOfBesselUniq
import Definitions.hex_6f.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecInfPf
import Definitions.hex_fe.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyJSZ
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
variable [Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc] [Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow]

theorem Formalism.L2.SG.RealObj.EnergyConvJ.realObj_inInfinityX_jsz (hJ : PI.BesselMapUniq.BesselMapUniq) {D : Formalism.BasicNotions.D7}
    (hg : Formalism.L2.SG.ConcreteSettingExists.GapHyp D) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (sc : ℝ)
    (hsc : 0 < sc) : Formalism.L2.SG.RealObj.InInfinityX X u u' sc := by sorry
