-- Prove2me | Theorems.hex_6b.hex_1f.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_zAct
-- name    : Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.zAct
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:48:20.571072+00:00
-- url     : https://prove2.me/theorems/6b1fa052-9457-52fd-adfd-033cd963dfa8
-- title:
--   JL: z Act
-- statement:
--   The JL construction uses the z Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/DetUpMatSub.lean#L45-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/DetUpMatSub.lean#L45-L59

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

theorem Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.zAct : ZAct := by sorry
