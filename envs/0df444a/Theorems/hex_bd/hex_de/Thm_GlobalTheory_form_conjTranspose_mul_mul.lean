-- Prove2me | Theorems.hex_bd.hex_de.Thm_GlobalTheory_form_conjTranspose_mul_mul
-- name    : GlobalTheory.form_conjTranspose_mul_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:13:23.531337+00:00
-- url     : https://prove2.me/theorems/bddee190-9e8f-52cc-b1bf-5350d1f374f2
-- title:
--   Global Theory: form conj Transpose mul mul
-- statement:
--   The Global Theory construction uses the form conj Transpose mul mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositiveEigenvectorOfSimilitudeUnique.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositiveEigenvectorOfSimilitudeUnique.lean#L26-L28

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_c1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormNegOnOrthogonalOfPositiveIndexOne
import Definitions.hex_6e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveEigenvectorOfSimilitudeUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory

theorem GlobalTheory.form_conjTranspose_mul_mul {n : ℕ} (A g : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    star u ⬝ᵥ (gᴴ * A * g) *ᵥ v = star (g *ᵥ u) ⬝ᵥ A *ᵥ (g *ᵥ v) := by sorry
