-- Prove2me | Theorems.hex_7f.hex_ab.Thm_Kyprianou_Ch10_Draft_exists_null_cadlag_compl
-- name    : Kyprianou.Ch10.Draft.exists_null_cadlag_compl
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T01:23:19.238073+00:00
-- url     : https://prove2.me/theorems/7fab68db-8620-5e34-bf3a-8a3f211e7645
-- title:
--   Uniform measurable null set containing the non-cadlag paths
-- statement:
--   Let $Y$ be a raw population process whose paths are almost surely càdlàg under each law $Y.\mathrm{law}\, x$. Then for each initial mass $x$ there is a single measurable null set $N_x$ containing every path that fails to be càdlàg. It is the union of the measurable null supersets of the complements of the two almost-sure clauses (right-continuity and left limits) of $\mathrm{HasAlmostSureCadlag}$.
--
--   This is the hinge of the cadlag-modification construction: one null set per law, independent of time, contains the whole disagreement set of the modification.
--
--   **Formalization Note** Lean states the non-cadlag set with the platform predicate `ProbabilityTheory.IsCadlag` applied to the path $t \mapsto Y.\mathrm{process}\, t\, \omega$.
-- source:
--   Kyprianou, Fluctuations of Levy Processes, Ch. 10 (Lamperti); r1-spike VERDICT.md §3 Key fact

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Draft.exists_null_cadlag_compl {Ω : Type} [MeasurableSpace Ω]
    (Y : Kyprianou.Ch10.CSBPRaw Ω)
    (hCad : Kyprianou.Ch10.StageDPathwise.HasAlmostSureCadlag Y)
    (x : Kyprianou.Ch10.Time) :
    ∃ N : Set Ω, MeasurableSet N ∧ Y.law x N = 0 ∧
      {ω | ¬ ProbabilityTheory.IsCadlag (fun t => Y.process t ω)} ⊆ N := by sorry
