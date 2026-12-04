-- Prove2me | Theorems.hex_da.hex_11.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_exists_rho
-- name    : Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.exists_rho
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:06:41.074161+00:00
-- url     : https://prove2.me/theorems/da115e36-5b8c-5979-8466-b06d2f78e8b4
-- title:
--   Nilradical Hermitian Frames: exists rho
-- statement:
--   The Nilradical Hermitian Frames construction uses the exists rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormSqLine.lean#L99-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormSqLine.lean#L99-L168

import Mathlib
import Definitions.hex_0b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MPFConjTranspose
import Definitions.hex_93.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormSqLine
import Theorems.hex_89.hex_62.Thm_P2M_Formalism_BasicNotions_Examples__CD_Chart_exists_rho_2d4d0a8259f7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.REAL
variable {n r k : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.exists_rho {e : Fin r → Fin n → ℂ} {z z' : Fin n → ℂ} {T T' : ℝ} (hdim : n = 2 * r + 1 + k)
    (hk : 1 ≤ k) (hsig : (Finset.univ.filter (fun i => ε i = false)).card = r + 1) (hez : ∀ a, hJ ε (e a) z = 0)
    (hzz : hJ ε z z = -(T : ℂ)) (hT : 0 < T) (hT' : 0 < T') :
    ∃ ρ : Matrix (Fin n) (Fin n) ℂ, UnitaryIsometries.IsIsom ε ρ ∧ (∀ a, ρ *ᵥ e a = e a) ∧
      Complex.normSq (hJ ε z (ρ *ᵥ z')) ≠ T * T' := by sorry
