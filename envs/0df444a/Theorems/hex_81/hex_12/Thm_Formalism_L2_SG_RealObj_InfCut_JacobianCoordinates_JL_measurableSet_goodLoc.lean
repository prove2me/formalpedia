-- Prove2me | Theorems.hex_81.hex_12.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_measurableSet_goodLoc
-- name    : Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.measurableSet_goodLoc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:55:44.712058+00:00
-- url     : https://prove2.me/theorems/81121ca6-eaa9-5e9c-ba17-ea4bc979524a
-- title:
--   JL: measurable Set good Loc
-- statement:
--   The JL construction uses the measurable Set good Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LintegralMulRightOfMap.lean#L59-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LintegralMulRightOfMap.lean#L59-L75

import Mathlib
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_be.hex_42.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LintegralMulRightOfMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL

theorem Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.measurableSet_goodLoc (r : ℕ) (T T' : ℝ) : MeasurableSet (GoodLoc (r := r) T T') := by sorry
