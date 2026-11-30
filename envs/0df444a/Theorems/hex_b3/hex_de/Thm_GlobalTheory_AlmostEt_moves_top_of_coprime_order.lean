-- Prove2me | Theorems.hex_b3.hex_de.Thm_GlobalTheory_AlmostEt_moves_top_of_coprime_order
-- name    : GlobalTheory.AlmostEt.moves_top_of_coprime_order
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:34:18.843429+00:00
-- url     : https://prove2.me/theorems/b3de26b0-f872-54ef-933f-c61df149afe6
-- title:
--   Almost Et: moves top of coprime order
-- statement:
--   The Almost Et construction uses the moves top of coprime order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MovesIntegersAlmostUnitOfCoprimeOrder.lean#L11-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MovesIntegersAlmostUnitOfCoprimeOrder.lean#L11-L54

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_84.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastEqOneOfCoprimeStatement
import Definitions.hex_f0.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPthPowerScaleThinShellStatement
import Definitions.hex_1c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MovesIntegersAlmostUnitOfCoprimeOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt

theorem GlobalTheory.AlmostEt.moves_top_of_coprime_order : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ), p.Prime →
    ∀ F : Subfield L, ApproxRoot p v F → 0 < v (p : L) → v (p : L) < 1 →
    ∀ (G : Type) [Group G] [MulSemiringAction G L], (∀ (g : G) (x : L), v (g • x) = v x) →
    ∀ σ : G, (∀ x ∈ F, σ • x = x) → ∀ l : ℕ, Nat.Coprime l p → σ ^ l = 1 →
    (∃ y : L, σ • y ≠ y) → Moves v ⊤ σ := by sorry
