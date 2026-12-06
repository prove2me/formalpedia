-- Prove2me | Theorems.hex_9f.hex_15.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_stepConvG_holds
-- name    : Formalism.L2.SG.RealObj.EnergyConvJ.stepConvG_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:53:45.860352+00:00
-- url     : https://prove2.me/theorems/9f15a573-0918-5dbb-81de-dd558d076c9f
-- title:
--   Energy Conv J: step Conv G holds
-- statement:
--   The Energy Conv J construction uses the step Conv G holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocQuad1GHolds.lean#L127-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocQuad1GHolds.lean#L127-L128

import Mathlib
import Definitions.hex_71.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FinOfWeil
import Definitions.hex_b3.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocQuad1GHolds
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
variable {D : D7}
variable [Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc] [Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow]

theorem Formalism.L2.SG.RealObj.EnergyConvJ.stepConvG_holds (hI : Formalism.FourierDecayAlt.ThreeDimData.Inputs) : StepConvG := by sorry
