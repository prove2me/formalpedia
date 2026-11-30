-- Prove2me | Theorems.hex_b0.hex_e3.Thm_GlobalTheory_KZ_BettiB_Add_eventually_ne_zero
-- name    : GlobalTheory.KZ.BettiB.Add.eventually_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:46:26.308988+00:00
-- url     : https://prove2.me/theorems/b0e321d9-018a-5c65-ab00-3e66939a5782
-- title:
--   Add: eventually ne zero
-- statement:
--   The Add construction uses the eventually ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BettiKummerRelationPadicAdd.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BettiKummerRelationPadicAdd.lean#L40-L48

import Mathlib
import Definitions.hex_91.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HsCodiscreteNeBot
import Definitions.hex_42.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BettiKummerRelationPadicAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.BettiB
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.BettiB GlobalTheory.KZ.BettiB.Add

theorem GlobalTheory.KZ.BettiB.Add.eventually_ne_zero {b : ℂ → ℂ} (hb : DifferentiableOn ℂ b Hs) (h : (b : Mero) ≠ 0) :
    ∀ᶠ z in Filter.codiscreteWithin Hs, b z ≠ 0 := by sorry
