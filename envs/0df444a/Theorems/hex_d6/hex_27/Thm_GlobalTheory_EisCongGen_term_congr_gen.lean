-- Prove2me | Theorems.hex_d6.hex_27.Thm_GlobalTheory_EisCongGen_term_congr_gen
-- name    : GlobalTheory.EisCongGen.term_congr_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:08:47.783784+00:00
-- url     : https://prove2.me/theorems/d627383b-2021-471b-8e11-12ad17680737
-- title:
--   Eis Cong Gen: term congr gen
-- statement:
--   The Eis Cong Gen construction uses the term congr gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntModLevelPrimePowEqAddMul.lean#L164-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntModLevelPrimePowEqAddMul.lean#L164-L183

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeMulBernoulliMem
import Definitions.hex_3b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntModLevelPrimePowEqAddMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois GlobalTheory.EisCong
open GlobalTheory GlobalTheory.EisCongGen
variable {K : Type} [Field K] [CharZero K]
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.EisCongGen.term_congr_gen (hp0 : (p : K) ≠ 0) {N : ℕ} (hN : 0 < N) (hpN : ¬ p ∣ N) (n k : ℕ) {A a₁ a : ℤ}
    (h : A ≡ a₁ [ZMOD ((N * p ^ n : ℕ) : ℤ)]) (ha : a₁ ≡ N * a [ZMOD (p : ℤ) ^ n]) :
    ∃ y ∈ pInt p K, (p : K) ^ (n * k) * ((A : K) / ((N * p ^ n : ℕ) : K)) ^ k = (a : K) ^ k + (p : K) ^ n * y := by sorry
