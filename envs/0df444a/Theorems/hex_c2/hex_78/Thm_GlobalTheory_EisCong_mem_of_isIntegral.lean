-- Prove2me | Theorems.hex_c2.hex_78.Thm_GlobalTheory_EisCong_mem_of_isIntegral
-- name    : GlobalTheory.EisCong.mem_of_isIntegral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:53:37.444806+00:00
-- url     : https://prove2.me/theorems/c27894ad-5a97-47ba-aad2-8674c4d9dfe2
-- title:
--   Eis Cong: mem of is Integral
-- statement:
--   The Eis Cong construction uses the mem of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeMulBernoulliMem.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeMulBernoulliMem.lean#L33-L34

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeMulBernoulliMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisCong
variable {K : Type} [Field K] [CharZero K]
variable {p : ℕ} [Fact p.Prime]
omit [CharZero K]

theorem GlobalTheory.EisCong.mem_of_isIntegral {x : K} (h : IsIntegral ℤ x) : x ∈ pInt p K := by sorry
