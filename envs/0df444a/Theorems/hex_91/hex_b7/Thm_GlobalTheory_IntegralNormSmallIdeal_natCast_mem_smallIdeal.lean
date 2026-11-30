-- Prove2me | Theorems.hex_91.hex_b7.Thm_GlobalTheory_IntegralNormSmallIdeal_natCast_mem_smallIdeal
-- name    : GlobalTheory.IntegralNormSmallIdeal.natCast_mem_smallIdeal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:55:25.814799+00:00
-- url     : https://prove2.me/theorems/91b7441e-ab49-4f37-9801-f733d9c14470
-- title:
--   Integral Norm Small Ideal: nat Cast mem small Ideal
-- statement:
--   The Integral Norm Small Ideal construction uses the nat Cast mem small Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPlaceOfEmbedding.lean#L70-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPlaceOfEmbedding.lean#L70-L75

import Mathlib
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPlaceOfEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntegralNormSmallIdeal
open NumberField

theorem GlobalTheory.IntegralNormSmallIdeal.natCast_mem_smallIdeal {l : ℕ} [Fact (Nat.Prime l)] {E : Type} [Field E]
    (c : E →+* PadicAlgCl l) : ((l : ℕ) : 𝓞 E) ∈ smallIdeal c := by sorry
