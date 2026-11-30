-- Prove2me | Theorems.hex_8a.hex_75.Thm_GlobalTheory_EisCongGen_const_j
-- name    : GlobalTheory.EisCongGen.const_j
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:07:53.53448+00:00
-- url     : https://prove2.me/theorems/8a75a7a4-fe93-562e-8d3e-de2c2452bb14
-- title:
--   Eis Cong Gen: const j
-- statement:
--   The Eis Cong Gen construction uses the const j property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntModLevelPrimePowEqAddMul.lean#L50-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntModLevelPrimePowEqAddMul.lean#L50-L83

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

theorem GlobalTheory.EisCongGen.const_j (hp2 : p ≠ 2) {N : ℕ} (hN : 0 < N) (hpN : ¬ p ∣ N) (n m : ℕ) (ζ : K) (a a₂ x s : ℤ)
    (hb : a % ((N * p ^ (n + 1) : ℕ) : ℤ) = N * x + s * (p : ℤ) ^ (n + 1)) :
    ∃ y ∈ pInt p K, (p : K) ^ ((n + 1) * (m + 1)) * const0 (m + 2) (N * p ^ (n + 1)) ζ a a₂ =
      -((x : K) ^ (m + 2) / (((m : K) + 2) * (p : K) ^ (n + 1)) + s * (x : K) ^ (m + 1) / N
        - (x : K) ^ (m + 1) / 2) + (p : K) ^ n * y := by sorry
