-- Prove2me | Theorems.hex_bf.hex_73.Thm_GlobalTheory_HermitianSignatureForms_bound_of_pos
-- name    : GlobalTheory.HermitianSignatureForms.bound_of_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:08:36.00627+00:00
-- url     : https://prove2.me/theorems/bf737911-e699-5869-8108-b99c0b37f1ee
-- title:
--   Hermitian Signature Forms: bound of pos
-- statement:
--   The Hermitian Signature Forms construction uses the bound of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L68-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L68-L101

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_10.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegDefiniteHyperplaneOfSignatureOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKCx
open scoped TensorProduct
open GlobalTheory GlobalTheory.HermitianSignatureForms
variable {n : ℕ}

theorem GlobalTheory.HermitianSignatureForms.bound_of_pos (q : (Fin n → ℂ) → ℝ) (hc : Continuous q)
    (hh : ∀ (t : ℝ) x, q ((t : ℂ) • x) = t ^ 2 * q x) (hp : ∀ x, x ≠ 0 → 0 < q x) :
    ∃ K : ℝ, ∀ (Y : Matrix (Fin n) (Fin n) ℂ) (s : ℝ), 0 ≤ s → (∀ x, q (Y *ᵥ x) = s * q x) →
      ∀ a b, ‖Y a b‖ ≤ K * √s := by sorry
