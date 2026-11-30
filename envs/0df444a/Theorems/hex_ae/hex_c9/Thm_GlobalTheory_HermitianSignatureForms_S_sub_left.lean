-- Prove2me | Theorems.hex_ae.hex_c9.Thm_GlobalTheory_HermitianSignatureForms_S_sub_left
-- name    : GlobalTheory.HermitianSignatureForms.S_sub_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:09:09.224145+00:00
-- url     : https://prove2.me/theorems/aec9d4f2-acdc-57ac-8d67-d80cb293f145
-- title:
--   Hermitian Signature Forms: S sub left
-- statement:
--   The Hermitian Signature Forms construction uses the S sub left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L42-L45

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

theorem GlobalTheory.HermitianSignatureForms.S_sub_left (H : Matrix (Fin n) (Fin n) ℂ) (x x' y : Fin n → ℂ) :
    S H (x - x') y = S H x y - S H x' y := by sorry
