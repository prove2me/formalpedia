-- Prove2me | Theorems.hex_8c.hex_76.Thm_GlobalTheory_HermitianSignatureForms_rearr
-- name    : GlobalTheory.HermitianSignatureForms.rearr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:18:56.795399+00:00
-- url     : https://prove2.me/theorems/8c76d481-2b0c-4693-9ed2-0e8519020ef5
-- title:
--   Hermitian Signature Forms: rearr
-- statement:
--   The Hermitian Signature Forms construction uses the rearr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L243-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L243-L257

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

theorem GlobalTheory.HermitianSignatureForms.rearr {h B B' Y C C' : Matrix (Fin n) (Fin n) ℂ} (hd : h.det ≠ 0) (hB : B * B' = 1) (hC : C * C' = 1)
    (s : ℂ) (hs : s ≠ 0) (e : Y * B * (h⁻¹ * Yᴴ * h) = s • C) :
    Yᴴ * (h * C') * Y = s • (h * B') := by sorry
