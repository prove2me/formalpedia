-- Prove2me | Theorems.hex_54.hex_7f.Thm_GlobalTheory_HermitianSignatureForms_S_sub_right
-- name    : GlobalTheory.HermitianSignatureForms.S_sub_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:09:18.456238+00:00
-- url     : https://prove2.me/theorems/547f12fb-0ad2-5e73-a5e1-b0bad2d70d4f
-- title:
--   Hermitian Signature Forms: S sub right
-- statement:
--   The Hermitian Signature Forms construction uses the S sub right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L37-L40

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

theorem GlobalTheory.HermitianSignatureForms.S_sub_right (H : Matrix (Fin n) (Fin n) ℂ) (x y y' : Fin n → ℂ) :
    S H x (y - y') = S H x y - S H x y' := by sorry
