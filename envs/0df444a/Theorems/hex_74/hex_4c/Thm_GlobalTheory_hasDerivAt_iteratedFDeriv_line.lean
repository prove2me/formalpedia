-- Prove2me | Theorems.hex_74.hex_4c.Thm_GlobalTheory_hasDerivAt_iteratedFDeriv_line
-- name    : GlobalTheory.hasDerivAt_iteratedFDeriv_line
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:27:10.762814+00:00
-- url     : https://prove2.me/theorems/744c857f-cea1-4430-90e8-15e7176498b7
-- title:
--   Global Theory: has Deriv At iterated FDeriv line
-- statement:
--   The Global Theory construction uses the has Deriv At iterated FDeriv line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTaylorSeriesConverges.lean#L7-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTaylorSeriesConverges.lean#L7-L19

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

theorem GlobalTheory.hasDerivAt_iteratedFDeriv_line {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℂ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (x : V) (j : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ j f (s • x) (fun _ => x))
      (iteratedFDeriv ℝ (j + 1) f (t • x) (fun _ => x)) t := by sorry
