-- Prove2me | Theorems.hex_a5.hex_5c.Thm_GlobalTheory_InvariantBotOrTop_bot_or_top
-- name    : GlobalTheory.InvariantBotOrTop.bot_or_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:55:23.291198+00:00
-- url     : https://prove2.me/theorems/a55c0f96-12ed-4842-97d3-3cba2880a950
-- title:
--   Invariant Bot Or Top: bot or top
-- statement:
--   The Invariant Bot Or Top construction uses the bot or top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantAll.lean#L35-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantAll.lean#L35-L70

import Mathlib
import Definitions.hex_4d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InvariantBotOrTop
open Matrix

theorem GlobalTheory.InvariantBotOrTop.bot_or_top {Γ k K : Type} [Field k] [Field K] [Algebra k K] {r : ℕ}
    (M : Γ → Matrix (Fin r) (Fin r) k) (hM : Submodule.span k (Set.range M) = ⊤)
    (W : Submodule K (Fin r → K))
    (hW : ∀ g, ∀ x ∈ W, (M g).map (algebraMap k K) *ᵥ x ∈ W) : W = ⊥ ∨ W = ⊤ := by sorry
