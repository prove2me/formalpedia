-- Prove2me | Theorems.hex_c3.hex_8b.Thm_NullConeAreaBand_disjoint_intervals_of_commutator_budget
-- name    : NullConeAreaBand.disjoint_intervals_of_commutator_budget
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T17:51:25.833771+00:00
-- url     : https://prove2.me/theorems/c38b5ec4-141b-49f9-a3f2-484c23b77de5
-- title:
--   Disjoint retained spectral intervals from a comparison bound
-- statement:
--   Let $\nu,\rho,\sigma,\epsilon$ be finite positive Borel measures on the real line. Assume $\nu$ is absolutely continuous with respect to Lebesgue measure, $\nu\le\rho+\sigma+\epsilon$, and
--   $$\sigma(\mathbb R)+\epsilon(\mathbb R)<\nu(\mathbb R).$$
--   Then there are countably many pairwise disjoint intervals of the form $(b_i,b_{i+1}]$, each with positive $\rho$ mass.
-- source:
--   Area spectral subspaces for the clock window in Chandrasekaran (2026), https://arxiv.org/html/2611.34924v1#S5.E2

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.CDF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
open MeasureTheory Set Filter ProbabilityTheory

theorem NullConeAreaBand.disjoint_intervals_of_commutator_budget
    (reference retained rejected error : Measure ℝ)
    [IsFiniteMeasure reference] [IsFiniteMeasure retained]
    [IsFiniteMeasure rejected] [IsFiniteMeasure error]
    (hreference : reference ≪ volume)
    (hdom : reference ≤ retained + rejected + error)
    (hmargin : rejected.real univ + error.real univ < reference.real univ) :
    ∃ b : ℕ → ℝ,
      Pairwise (fun i j => Disjoint (Ioc (b i) (b (i + 1))) (Ioc (b j) (b (j + 1)))) ∧
      ∀ i, retained (Ioc (b i) (b (i + 1))) ≠ 0 := by sorry
