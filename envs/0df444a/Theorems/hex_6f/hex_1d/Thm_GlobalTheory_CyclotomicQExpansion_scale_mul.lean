-- Prove2me | Theorems.hex_6f.hex_1d.Thm_GlobalTheory_CyclotomicQExpansion_scale_mul
-- name    : GlobalTheory.CyclotomicQExpansion.scale_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:43:48.334083+00:00
-- url     : https://prove2.me/theorems/6f1d345c-284c-4983-9d48-f3dfb632f1bb
-- title:
--   Cyclotomic QExpansion: scale mul
-- statement:
--   The Cyclotomic QExpansion construction uses the scale mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SubstUpperTriangularHahnMulAndOne.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SubstUpperTriangularHahnMulAndOne.lean#L84-L86

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
import Theorems.hex_05.hex_f9.Thm_GlobalTheory_CyclotomicQExpansion_Api_scale_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion
open GlobalTheory GlobalTheory.CyclotomicQExpansion
variable {R : Type*} [CommRing R]

theorem GlobalTheory.CyclotomicQExpansion.scale_mul {a : ℚ} (ha : 0 < a) (φ ψ : HahnSeries ℚ R) : scale a (φ * ψ) = scale a φ * scale a ψ := by sorry
