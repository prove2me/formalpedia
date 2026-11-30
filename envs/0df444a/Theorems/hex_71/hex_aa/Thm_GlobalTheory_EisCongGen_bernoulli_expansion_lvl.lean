-- Prove2me | Theorems.hex_71.hex_aa.Thm_GlobalTheory_EisCongGen_bernoulli_expansion_lvl
-- name    : GlobalTheory.EisCongGen.bernoulli_expansion_lvl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:08:17.058449+00:00
-- url     : https://prove2.me/theorems/71aa2822-90f8-4f2f-bed5-fdaf7eab3584
-- title:
--   Eis Cong Gen: bernoulli expansion lvl
-- statement:
--   The Eis Cong Gen construction uses the bernoulli expansion lvl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntModLevelPrimePowEqAddMul.lean#L12-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntModLevelPrimePowEqAddMul.lean#L12-L45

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

theorem GlobalTheory.EisCongGen.bernoulli_expansion_lvl (hp2 : p ≠ 2) (n m N : ℕ) (hN : 0 < N) (b : ℤ) :
    ∃ y ∈ pInt p K, ((N : K) * (p : K) ^ (n + 1)) ^ (m + 1) *
        (((Polynomial.bernoulli (m + 2)).eval ((b : ℚ) / ((N : ℚ) * (p : ℚ) ^ (n + 1))) / ((m + 2 : ℕ) : ℚ) : ℚ) : K) =
      (b : K) ^ (m + 2) / (((m : K) + 2) * ((N : K) * (p : K) ^ (n + 1))) - (b : K) ^ (m + 1) / 2 + (p : K) ^ n * y := by sorry
