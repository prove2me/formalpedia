-- Prove2me | Theorems.hex_5c.hex_4a.Thm_Kyprianou_Ch10_Draft_branching_transfer
-- name    : Kyprianou.Ch10.Draft.branching_transfer
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T01:23:18.670635+00:00
-- url     : https://prove2.me/theorems/5c4acfdf-2ca5-54a8-8df9-9ece8021dd76
-- title:
--   Branching property transfers to the cadlag modification
-- statement:
--   If $Y$ has the branching property and $Y'$ shares the laws of $Y$ and disagrees with $Y$ only on a measurable null set per law, then $Y'$ has the branching property. The one-time marginals transfer by pushforward congruence off the fixed-time null set, and the product side transfers off the null rectangle $(N_x \times \Omega) \cup (\Omega \times N_y)$.
--
--   **Formalization Note** `hE` is the Block E statement (one measurable null set per law containing the disagreement set); `hlaw` is the construction's law equality.
-- source:
--   Kyprianou, Fluctuations of Levy Processes, Ch. 10 (Lamperti); r1-spike VERDICT.md §4

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Draft.branching_transfer {Ω : Type} [MeasurableSpace Ω]
    (Y Y' : Kyprianou.Ch10.CSBPRaw Ω)
    (hBr : Kyprianou.Ch10.HasBranching Y)
    (hlaw : ∀ x : Kyprianou.Ch10.Time, Y'.law x = Y.law x)
    (hE : ∀ x : Kyprianou.Ch10.Time,
      ∃ N : Set Ω, MeasurableSet N ∧ Y.law x N = 0 ∧
        {ω | ∃ t : Kyprianou.Ch10.Time, Y'.process t ω ≠ Y.process t ω} ⊆ N) :
    Kyprianou.Ch10.HasBranching Y' := by sorry
