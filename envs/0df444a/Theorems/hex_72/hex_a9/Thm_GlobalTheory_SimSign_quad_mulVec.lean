-- Prove2me | Theorems.hex_72.hex_a9.Thm_GlobalTheory_SimSign_quad_mulVec
-- name    : GlobalTheory.SimSign.quad_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:27:35.746279+00:00
-- url     : https://prove2.me/theorems/72a90518-d275-5f13-bee4-5fc8d373c8ab
-- title:
--   Sim Sign: quad mul Vec
-- statement:
--   The Sim Sign construction uses the quad mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HopfOrderScalarExtension.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HopfOrderScalarExtension.lean#L26-L29

import Mathlib
import Definitions.hex_ef.hex_68.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealPointsToUnitaryGroupVal
import Definitions.hex_5a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLeCardOfVanish
import Definitions.hex_85.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HopfOrderScalarExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.LKTrip GlobalTheory.HTBetti GlobalTheory.Kg
open scoped TensorProduct Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.SimSign
open Matrix
variable {n : ℕ}

theorem GlobalTheory.SimSign.quad_mulVec (h X : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    star (X *ᵥ u) ⬝ᵥ h *ᵥ (X *ᵥ u) = star u ⬝ᵥ (Xᴴ * h * X) *ᵥ u := by sorry
