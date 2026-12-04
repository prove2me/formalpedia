-- Prove2me | Theorems.hex_ba.hex_ee.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_exists_pow_mul_pred_ge
-- name    : Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.exists_pow_mul_pred_ge
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:48:56.229268+00:00
-- url     : https://prove2.me/theorems/baeeea88-3f58-5de2-849e-179a52786061
-- title:
--   JL: exists pow mul pred ge
-- statement:
--   The JL construction uses the exists pow mul pred ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ExistsPowMulPredGe.lean#L185-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ExistsPowMulPredGe.lean#L185-L215

import Mathlib
import Definitions.hex_60.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacLocOfHpk
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_50.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ExistsPowMulPredGe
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
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
variable {n r k : ℕ} {ε : Fin n → Bool} {e : Fin r → Fin n → ℂ} {z z' : Fin n → ℂ} {T T' : ℝ}

theorem Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.exists_pow_mul_pred_ge (hF : FrameLoc ε k e z z' T T') (d : Fin r → ℂ) :
    ∃ n0 : Formalism.REAL.UJ ε, (∀ a, uMat n0 *ᵥ e a = e a) ∧ uMat n0 *ᵥ z' = z' + ∑ a, d a • e a ∧
      uMat n0 *ᵥ (∑ a, d a • e a) = ∑ a, d a • e a := by sorry
