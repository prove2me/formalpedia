-- Prove2me | Theorems.hex_74.hex_db.Thm_GlobalTheory_schwartz_tendsto_of_weak_of_bdd
-- name    : GlobalTheory.schwartz_tendsto_of_weak_of_bdd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:34:59.573348+00:00
-- url     : https://prove2.me/theorems/74dbc579-bb3f-4eca-a219-b9259c95089d
-- title:
--   Global Theory: schwartz tendsto of weak of bdd
-- statement:
--   The Global Theory construction uses the schwartz tendsto of weak of bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeakBoundedSchwartzTendsto.lean#L70-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeakBoundedSchwartzTendsto.lean#L70-L130

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_31.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakBoundedSchwartzTendsto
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
open SchwartzWeakSeq

theorem GlobalTheory.schwartz_tendsto_of_weak_of_bdd {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (f : ℕ → SchwartzMap V ℂ) (f₀ : SchwartzMap V ℂ)
    (hw : ∀ T : SchwartzMap V ℂ →L[ℂ] ℂ, Tendsto (fun j => T (f j)) atTop (𝓝 (T f₀)))
    (hb : ∀ k n : ℕ, BddAbove (Set.range fun j => SchwartzMap.seminorm ℂ k n (f j))) :
    Tendsto f atTop (𝓝 f₀) := by sorry
