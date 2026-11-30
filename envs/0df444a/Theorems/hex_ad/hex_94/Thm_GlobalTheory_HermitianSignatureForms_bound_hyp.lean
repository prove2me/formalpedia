-- Prove2me | Theorems.hex_ad.hex_94.Thm_GlobalTheory_HermitianSignatureForms_bound_hyp
-- name    : GlobalTheory.HermitianSignatureForms.bound_hyp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:09:18.878919+00:00
-- url     : https://prove2.me/theorems/ad9437d8-18cb-58ac-8ff5-804eaf7dbecc
-- title:
--   Hermitian Signature Forms: bound hyp
-- statement:
--   The Hermitian Signature Forms construction uses the bound hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L123-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L123-L182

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

theorem GlobalTheory.HermitianSignatureForms.bound_hyp (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian) (l : Fin n → ℂ)
    (hneg : ∀ x, x ≠ 0 → l ⬝ᵥ x = 0 → (S H x x).re < 0) (z : Fin n → ℂ) (hz : 0 < (S H z z).re) :
    ∃ K : ℝ, ∀ (Y : Matrix (Fin n) (Fin n) ℂ) (s : ℝ), 0 < s → Yᴴ * H * Y = (s : ℂ) • H →
      (∃ c : ℂ, Y *ᵥ z = c • z) → ∀ a b, ‖Y a b‖ ≤ K * √s := by sorry
