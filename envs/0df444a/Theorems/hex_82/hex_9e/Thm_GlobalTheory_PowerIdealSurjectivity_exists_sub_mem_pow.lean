-- Prove2me | Theorems.hex_82.hex_9e.Thm_GlobalTheory_PowerIdealSurjectivity_exists_sub_mem_pow
-- name    : GlobalTheory.PowerIdealSurjectivity.exists_sub_mem_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T18:53:03.562679+00:00
-- url     : https://prove2.me/theorems/829e5ffa-5b02-4bd6-8a4b-45f056e0a2fb
-- title:
--   Power Ideal Surjectivity: exists sub mem pow
-- statement:
--   The Power Ideal Surjectivity construction uses the exists sub mem pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSpanSubMemSq.lean#L48-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSpanSubMemSq.lean#L48-L93

import Definitions.hex_8d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FinrankOfIsStandardSmoothOfRelativeDimension
import Definitions.hex_38.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpanSubMemSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PowerIdealSurjectivity
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A]

theorem GlobalTheory.PowerIdealSurjectivity.exists_sub_mem_pow (B : Subalgebra O A) (I : Ideal A)
    (h0 : ∀ a, ∃ b ∈ B, a - b ∈ I) (h1 : ∀ c ∈ I, ∃ m ∈ B, m ∈ I ∧ c - m ∈ I ^ 2) (n : ℕ) (a : A) :
    ∃ b ∈ B, a - b ∈ I ^ (n + 1) := by sorry
