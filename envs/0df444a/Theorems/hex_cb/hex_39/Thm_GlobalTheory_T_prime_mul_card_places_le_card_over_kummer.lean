-- Prove2me | Theorems.hex_cb.hex_39.Thm_GlobalTheory_T_prime_mul_card_places_le_card_over_kummer
-- name    : GlobalTheory.T.prime_mul_card_places_le_card_over_kummer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:24:43.949982+00:00
-- url     : https://prove2.me/theorems/cb3995ce-71b1-5975-98f7-72cf9adf205b
-- title:
--   T: prime mul card places le card over kummer
-- statement:
--   The T construction uses the prime mul card places le card over kummer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/PrimeMulCardPlacesLeCardOverKummerStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/PrimeMulCardPlacesLeCardOverKummerStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ff.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PrimeMulCardPlacesLeCardOverKummer
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_d5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PrimeMulCardPlacesLeCardOverKummerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prime_mul_card_places_le_card_over_kummer : ∀ (p : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ζ δ : F) (θ : E) (σ : E ≃ₐ[F] E), IsKum p ζ δ θ σ → ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (SE : Finset (HeightOneSpectrum (𝓞 E))), (∀ w : HeightOneSpectrum (𝓞 E), w ∈ SE ↔ w.under (𝓞 F) ∈ S) → p * S.card ≤ SE.card + (p - 1) * tNon p F δ S := by sorry
