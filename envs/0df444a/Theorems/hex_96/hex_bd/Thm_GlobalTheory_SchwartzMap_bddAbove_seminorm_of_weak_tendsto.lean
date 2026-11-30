-- Prove2me | Theorems.hex_96.hex_bd.Thm_GlobalTheory_SchwartzMap_bddAbove_seminorm_of_weak_tendsto
-- name    : GlobalTheory.SchwartzMap.bddAbove_seminorm_of_weak_tendsto
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:04:47.506568+00:00
-- url     : https://prove2.me/theorems/96bd1c2d-3b06-4798-a7a0-e80c9e507456
-- title:
--   Schwartz Map: bdd Above seminorm of weak tendsto
-- statement:
--   The Schwartz Map construction uses the bdd Above seminorm of weak tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeaklyConvergentSchwartzBounded.lean#L114-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeaklyConvergentSchwartzBounded.lean#L114-L154

import Mathlib
import Definitions.hex_a8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeaklyConvergentSchwartzBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory
open GlobalTheory.WeakBddSchwartz

theorem GlobalTheory.SchwartzMap.bddAbove_seminorm_of_weak_tendsto :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (f : ℕ → SchwartzMap V ℂ) (f₀ : SchwartzMap V ℂ),
      (∀ T : SchwartzMap V ℂ →L[ℂ] ℂ, Tendsto (fun j => T (f j)) atTop (𝓝 (T f₀))) →
      ∀ k n : ℕ, BddAbove (Set.range fun j => SchwartzMap.seminorm ℂ k n (f j)) := by sorry
