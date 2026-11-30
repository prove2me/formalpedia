-- Prove2me | Theorems.hex_5e.hex_ee.Thm_GlobalTheory_iteratedDeriv_comp_line
-- name    : GlobalTheory.iteratedDeriv_comp_line
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:29:38.407737+00:00
-- url     : https://prove2.me/theorems/5eee9ada-b154-42a6-97d0-34e538d8351b
-- title:
--   Global Theory: iterated Deriv comp line
-- statement:
--   The Global Theory construction uses the iterated Deriv comp line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTaylorSeriesConverges.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTaylorSeriesConverges.lean#L21-L29

import Mathlib
import Definitions.hex_3d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTaylorSeriesConverges
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap Filter Topology
open scoped Nat
open GlobalTheory

theorem GlobalTheory.iteratedDeriv_comp_line {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℂ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (x : V) :
    ∀ j : ℕ, iteratedDeriv j (fun s : ℝ => f (s • x)) =
      fun s => iteratedFDeriv ℝ j f (s • x) (fun _ => x)
  := by sorry
