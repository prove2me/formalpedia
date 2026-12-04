-- Prove2me | Theorems.hex_c4.hex_ee.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_upMat_lower
-- name    : Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.upMat_lower
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:48:41.398379+00:00
-- url     : https://prove2.me/theorems/c4eed260-2e45-50ba-9b5f-b383f7fd2fff
-- title:
--   JL: up Mat lower
-- statement:
--   The JL construction uses the up Mat lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/DetUpMatSub.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/DetUpMatSub.lean#L61-L64

import Mathlib
import Definitions.hex_f4.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_GradedDegreeZeroIsLocal
import Definitions.hex_5c.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DetUpMatSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting

theorem Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.upMat_lower {r : ℕ} (y : UC r) (a b : Fin (r + 1)) (h : b < a) : upMat y a b = 0 := by sorry
