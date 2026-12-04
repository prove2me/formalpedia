-- Prove2me | Theorems.hex_6d.hex_76.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_StepDiagDC_holds
-- name    : Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.StepDiagDC_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:36:50.607153+00:00
-- url     : https://prove2.me/theorems/6d764bb8-f10a-5e18-b86a-0948e475bd58
-- title:
--   Unitary Isometries: Step Diag DC holds
-- statement:
--   The Unitary Isometries construction uses the Step Diag DC holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianZZEqNeg.lean#L285-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianZZEqNeg.lean#L285-L303

import Mathlib
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_00.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianZZEqNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj

theorem Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.StepDiagDC_holds : StepDiagDC := by sorry
