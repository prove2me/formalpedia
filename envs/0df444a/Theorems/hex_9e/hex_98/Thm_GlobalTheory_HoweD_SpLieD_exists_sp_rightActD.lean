-- Prove2me | Theorems.hex_9e.hex_98.Thm_GlobalTheory_HoweD_SpLieD_exists_sp_rightActD
-- name    : GlobalTheory.HoweD.SpLieD.exists_sp_rightActD
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:53:32.52748+00:00
-- url     : https://prove2.me/theorems/9e98bb42-6c0d-506b-b7b4-3b3fe8c88ba0
-- title:
--   Sp Lie D: exists sp right Act D
-- statement:
--   The Sp Lie D construction uses the exists sp right Act D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticLieRightActionRealCoordinates.lean#L14-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticLieRightActionRealCoordinates.lean#L14-L73

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_b8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLieOfIndefiniteUnitaryLieRightAc
import Definitions.hex_7e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLieRightActionRealCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open MeasureTheory Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealWeil
open GlobalTheory.HoweD
open GlobalTheory GlobalTheory.HoweD GlobalTheory.HoweD.SpLieD
open Matrix GlobalTheory.RealLift.SpLie

theorem GlobalTheory.HoweD.SpLieD.exists_sp_rightActD : ∀ (ι l : Type) [Fintype ι] [DecidableEq ι] [Fintype l] [DecidableEq l] (P Q R S : ι → ℕ)
    (φ : (∀ w : ι, Matrix (Ix (P w) (Q w)) (Ix (R w) (S w)) ℂ) ≃ₗ[ℝ] (l ⊕ l → ℝ)),
    (∀ c c', sympl (φ c) (φ c') = 2 * (∑ w, ∑ a, ∑ b, lineSign a b * c w a b * star (c' w a b)).im) →
    ∀ Y : ∀ w : ι, Mat (R w) (S w), (∀ w, Y w ∈ upq (R w) (S w)) →
    ∃ Z ∈ LieAlgebra.Symplectic.sp l ℝ, (∀ c, Z *ᵥ φ c = φ fun w => c w * (Y w)ᵀ) ∧
      ∀ (t : ℝ) c, NormedSpace.exp (t • Z) *ᵥ φ c = φ fun w => c w * (NormedSpace.exp (t • Y w))ᵀ := by sorry
