-- Prove2me | Theorems.hex_5e.hex_91.Thm_Kyprianou_Ch10_Draft_disagreement_subset_null
-- name    : Kyprianou.Ch10.Draft.disagreement_subset_null
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T01:23:18.269821+00:00
-- url     : https://prove2.me/theorems/5e9119fe-29a9-5ef3-9f7e-96cec132a9b1
-- title:
--   Modification disagreement set is contained in a measurable null set
-- statement:
--   Let $Y'$ be a modification of $Y$ that agrees with $Y$ at every time on every càdlàg path (the content of the rational-skeleton extension: on a good path the cadlag extension is the path itself). Then for each initial mass $x$, the disagreement set $\{\omega : \exists t,\, Y'_t(\omega) \ne Y_t(\omega)\}$ is contained in a measurable null set $N_x$ under $Y.\mathrm{law}\, x$ — namely the null set of the previous lemma. Every transfer below uses this and nothing else about the construction.
--
--   **Formalization Note** The hypothesis `hAgree` is the exact content of the extension lemmas (uniqueness of the cadlag extension on rational skeletons); the assembly discharges it from those lemmas.
-- source:
--   Kyprianou, Fluctuations of Levy Processes, Ch. 10 (Lamperti); r1-spike VERDICT.md §3 Key fact

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Draft.disagreement_subset_null {Ω : Type} [MeasurableSpace Ω]
    (Y Y' : Kyprianou.Ch10.CSBPRaw Ω)
    (hCad : Kyprianou.Ch10.StageDPathwise.HasAlmostSureCadlag Y)
    (hAgree : ∀ ω : Ω,
      ProbabilityTheory.IsCadlag (fun t => Y.process t ω) →
      ∀ t : Kyprianou.Ch10.Time, Y'.process t ω = Y.process t ω)
    (x : Kyprianou.Ch10.Time) :
    ∃ N : Set Ω, MeasurableSet N ∧ Y.law x N = 0 ∧
      {ω | ∃ t : Kyprianou.Ch10.Time, Y'.process t ω ≠ Y.process t ω} ⊆ N := by sorry
