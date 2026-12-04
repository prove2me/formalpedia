-- Prove2me | Theorems.hex_d9.hex_6c.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_haar_disintegration_of_local
-- name    : Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.haar_disintegration_of_local
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:21:13.639155+00:00
-- url     : https://prove2.me/theorems/d96c94c2-6479-5295-9f66-470a4704cf78
-- title:
--   Unitary Isometries: haar disintegration of local
-- statement:
--   The Unitary Isometries construction uses the haar disintegration of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HaarDisintegrationOfLocal.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HaarDisintegrationOfLocal.lean#L6-L8

import Mathlib
import Definitions.hex_00.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianZZEqNeg
import Definitions.hex_c5.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HaarDisintegrationOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries

theorem Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.haar_disintegration_of_local (h5 : JacobianCoordinates.P5) (hJ : JacobianCoordinates.JacLoc) (hS : JacobianCoordinates.SecMeasLoc) (hU : JacobianCoordinates.UnimodLoc)
    (hN : JacobianCoordinates.NHLoc) (hR : StepReal) : HaarDisintegrationReal := by sorry
