-- Prove2me | Theorems.hex_66.hex_29.Thm_GlobalTheory_KummerEisensteinGalois_smF_one_mem_subring
-- name    : GlobalTheory.KummerEisensteinGalois.smF_one_mem_subring
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:01:08.577833+00:00
-- url     : https://prove2.me/theorems/66291580-55d1-5900-938c-62d15d51fb71
-- title:
--   Kummer Eisenstein Galois: sm F one mem subring
-- statement:
--   The Kummer Eisenstein Galois construction uses the sm F one mem subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedEisensteinFxCoefficientSeqOneMemSubring.lean#L10-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedEisensteinFxCoefficientSeqOneMemSubring.lean#L10-L66

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_2d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedEisensteinFxCoefficientSeqOneMemSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.KummerEisensteinGalois
open Finset

theorem GlobalTheory.KummerEisensteinGalois.smF_one_mem_subring : ∀ (K : Type) [Field K] [CharZero K]
    (R : Subring K) (c M : ℕ) (ζ : K) (a b : ℤ),
    0 < M → Nat.Coprime c M → ¬ (M : ℤ) ∣ a → ζ ^ b ∈ R → ζ ^ (-b) ∈ R →
    ∀ n : ℕ, _root_.GlobalTheory.KummerEisensteinGalois.smF (c : ℤ) 1 M ζ a b n ∈ R := by sorry
