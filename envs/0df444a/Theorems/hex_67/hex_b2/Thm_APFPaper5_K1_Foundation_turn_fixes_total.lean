-- Prove2me | Theorems.hex_67.hex_b2.Thm_APFPaper5_K1_Foundation_turn_fixes_total
-- name    : APFPaper5.K1.Foundation.turn_fixes_total
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-02T21:53:32.00997+00:00
-- url     : https://prove2.me/theorems/67b2dd6d-9f37-5df7-959c-2a0801a99d01
-- title:
--   When a score-preserving map fixes the total
-- statement:
--   For a real bilinear score, let a set of vectors separate the first slot, so a vector scoring zero against every member is zero. Suppose a map preserves every pair score and each marked vector has a preimage among the marks. A supplied vector that scores one against every mark is fixed by that map. This applies to marks and maps of the coefficient space for the original occupant’s finite, injectively indexed selection of tested distinctions.
-- source:
--   Sib v15 frozen source: Theorems/Thm_APFPaper5_K1_turn_structure.lean:63; Papers/Paper 05 - Quantum Structure - Hilbert Space and Born Rule/Paper_5_Quantum_Structure_Hilbert_Born_Supplement_v7.33.tex, 427-470; Artifacts_2026-11-12_session/claude/EthanBrooke-01WrrBvu/RULING_cross_term_and_preservation_2026-11-12.md, standing

import Definitions.hex_94.hex_23.Def_APFK1_FiniteRecordScore
import Mathlib.Tactic.Ring

set_option autoImplicit false
open APFOccupantScore.APFPaper5.K1
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem APFPaper5.K1.Foundation.turn_fixes_total (B : V → V → ℝ) (hB : IsBilinear B) (Marks : Set V)
    (hspan : ∀ v : V, (∀ m ∈ Marks, B v m = 0) → v = 0) (T : V → V)
    (hiso : ∀ a b : V, B (T a) (T b) = B a b)
    (honto : ∀ m ∈ Marks, ∃ n ∈ Marks, T n = m) (e : V)
    (hnorm : ∀ m ∈ Marks, B e m = 1) : T e = e := by sorry
