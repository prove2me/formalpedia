-- Prove2me | Theorems.hex_72.hex_69.Thm_GlobalTheory_HermitianSignatureForms_exists_diag
-- name    : GlobalTheory.HermitianSignatureForms.exists_diag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:08:25.2293+00:00
-- url     : https://prove2.me/theorems/7269ae1b-6429-5178-8806-d8fa4888da1a
-- title:
--   Hermitian Signature Forms: exists diag
-- statement:
--   The Hermitian Signature Forms construction uses the exists diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L184-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L184-L196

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

theorem GlobalTheory.HermitianSignatureForms.exists_diag {h : Matrix (Fin n) (Fin n) ℂ} (hh : h.IsHermitian) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hZ : IsUnit Z) : ∃ P : Matrix (Fin n) (Fin n) ℂ, (∀ x, P *ᵥ x = 0 → x = 0) ∧
      ∀ x, (S (Zᴴ * h * Z) x x).re = ∑ i, hh.eigenvalues i * ‖(P *ᵥ x) i‖ ^ 2 := by sorry
