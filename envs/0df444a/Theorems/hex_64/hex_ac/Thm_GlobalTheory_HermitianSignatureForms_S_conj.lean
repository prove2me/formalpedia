-- Prove2me | Theorems.hex_64.hex_ac.Thm_GlobalTheory_HermitianSignatureForms_S_conj
-- name    : GlobalTheory.HermitianSignatureForms.S_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:08:35.971348+00:00
-- url     : https://prove2.me/theorems/64acab8c-513d-5f89-86cc-ac31346c87db
-- title:
--   Hermitian Signature Forms: S conj
-- statement:
--   The Hermitian Signature Forms construction uses the S conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L17-L20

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

theorem GlobalTheory.HermitianSignatureForms.S_conj (P D : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    S (Pᴴ * D * P) x y = S D (P *ᵥ x) (P *ᵥ y) := by sorry
