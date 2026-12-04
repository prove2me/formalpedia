-- Prove2me | Theorems.hex_c6.hex_d6.Thm_P2M_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_PF_dot_bvec__c6522ddc5d90
-- name    : P2M_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_PF_dot_bvec__c6522ddc5d90
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:49:04.048129+00:00
-- url     : https://prove2.me/theorems/c6d650cb-fa62-50b1-9408-c21562cf89a0
-- title:
--   P2 M Formalism L2 SG Real Obj Inf Cut Jacobian Coordinates JL PF dot bvec  c6522ddc5d90: P2 M Formalism L2 SG Real Obj Inf Cut Jacobian Coordinates JL PF dot bvec  c6522ddc5d90
-- statement:
--   The P2 M Formalism L2 SG Real Obj Inf Cut Jacobian Coordinates JL PF dot bvec  c6522ddc5d90 construction uses the P2 M Formalism L2 SG Real Obj Inf Cut Jacobian Coordinates JL PF dot bvec  c6522ddc5d90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HpkMulVecEs.lean#L76-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HpkMulVecEs.lean#L76-L77

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_02.hex_e8.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GNonneg
import Definitions.hex_da.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HpkMulVecEs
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
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.PF
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries

theorem P2M_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_PF_dot_bvec__c6522ddc5d90 {n : ℕ} (v : Fin n → ℂ) (i : Fin n) : star (Formalism.QuantumDeterminants.bvec i) ⬝ᵥ v = v i := by sorry

alias «Formalism».«L2».«SG».«RealObj».«InfCut».«JacobianCoordinates».«JL».«PF».«dot_bvec'» := P2M_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_PF_dot_bvec__c6522ddc5d90
