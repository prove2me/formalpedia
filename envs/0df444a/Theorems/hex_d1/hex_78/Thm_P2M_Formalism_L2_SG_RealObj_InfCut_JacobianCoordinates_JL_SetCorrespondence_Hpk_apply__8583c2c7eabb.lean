-- Prove2me | Theorems.hex_d1.hex_78.Thm_P2M_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_Hpk_apply__8583c2c7eabb
-- name    : P2M_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_Hpk_apply__8583c2c7eabb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:55:38.735149+00:00
-- url     : https://prove2.me/theorems/d17892da-0775-5185-8134-3b0d7b19569a
-- title:
--   P2 M Formalism L2 SG Real Obj Inf Cut Jacobian Coordinates JL Set Correspondence Hpk apply  8583c2c7eabb: P2 M Formalism L2 SG Real Obj Inf Cut Jacobian Coordinates JL Set Correspondence Hpk apply  85
-- statement:
--   The P2 M Formalism L2 SG Real Obj Inf Cut Jacobian Coordinates JL Set Correspondence Hpk apply  8583c2c7eabb construction uses the P2 M Formalism L2 SG Real Obj Inf Cut Jacobian Coordinates JL Set Correspondence Hpk apply  8583c2c7eabb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MulVecMapMem.lean#L119-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MulVecMapMem.lean#L119-L123

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_ba.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MulVecMapMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
open Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence
variable {k r : ℕ}

theorem P2M_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_Hpk_apply__8583c2c7eabb (i j : Fin (2 * r + k + 1)) : Formalism.QuantumDeterminants.Hpk k r i j =
    if i.val < r ∧ i.val + j.val = 2 * r + k then 1
    else if j.val < r ∧ i.val + j.val = 2 * r + k then 1
    else if r ≤ i.val ∧ i.val ≤ r + k ∧ i.val = j.val then (if i.val = r + k then -1 else 1) else 0 := by sorry

alias «Formalism».«L2».«SG».«RealObj».«InfCut».«JacobianCoordinates».«JL».«SetCorrespondence».«Hpk_apply'» := P2M_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_Hpk_apply__8583c2c7eabb
