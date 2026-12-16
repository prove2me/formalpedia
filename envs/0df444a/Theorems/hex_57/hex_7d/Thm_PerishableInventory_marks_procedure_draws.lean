-- Prove2me | Theorems.hex_57.hex_7d.Thm_PerishableInventory_marks_procedure_draws
-- name    : PerishableInventory.marks_procedure_draws
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T18:52:55.721474+00:00
-- url     : https://prove2.me/theorems/577d8d09-6c79-5be1-a6df-d101e42ef159
-- title:
--   Proposition 2: the procedure uses at most $\widehat n/\mathbb P(D\ge z^*)$ simulated demands in expectation
-- statement:
--   Under the assumptions of Theorem 1 (i.i.d. nonnegative daily demand with law $\mu$ and finite mean, shelf life $m\ge1$, costs $h>0$, $p>0$, $w\ge0$), let $z^*$ be the newsvendor target and $\alpha=\mathbb P(D\ge z^*)$. The procedure of Proposition 2, run on the demands of a demand environment as simulated draws, uses at most $\widehat n/\alpha$ draws in expectation:
--
--   $$\mathbb E\,[\text{number of draws}]\ \le\ \frac{\widehat n}{\alpha}.$$
--
--   Each of its $\widehat n$ iterations draws demands through the first demand of at least $z^*$, a clearing cycle whose length is geometric with mean $1/\alpha$. This is the last sentence of the proof of Proposition 2 in the source paper, which also notes $\alpha\ge h/(p+h)$.
--
--   **Formalization Note** The count is `markDraws` from `perishable_inventory_marks`; $\alpha$ is `μ (Set.Ici (nvTarget μ h p))` and both sides are in $[0,\infty]$. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, arXiv:2612.23335 (https://arxiv.org/abs/2612.23335), Section 4.1, Proposition 2, p. 12; proof in Online Appendix B.2, last sentence, p. ec14.

import Mathlib
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem marks_procedure_draws (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (S : DemandEnv μ) :
    ∫⁻ ω, (markDraws μ m h p w x (fun i => S.D i ω) : ℝ≥0∞) ∂S.P
      ≤ (markIterations h p w x : ℝ≥0∞) / μ (Set.Ici (nvTarget μ h p)) := by sorry

end PerishableInventory
