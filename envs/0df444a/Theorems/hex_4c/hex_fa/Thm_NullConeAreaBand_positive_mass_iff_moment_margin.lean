-- Prove2me | Theorems.hex_4c.hex_fa.Thm_NullConeAreaBand_positive_mass_iff_moment_margin
-- name    : NullConeAreaBand.positive_mass_iff_moment_margin
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T17:55:25.162792+00:00
-- url     : https://prove2.me/theorems/4cfaddce-f0e8-5199-a8f0-847f85e0164f
-- title:
--   Detecting strict spectral admission with a finite moment
-- statement:
--   Let $\mu$ be a finite measure and $f$ a measurable function taking values in $[0,1]$. For $c\ge 0$, the set $\{x:f(x)>c\}$ has positive $\mu$ mass if and only if some integer $n\ge 0$ satisfies
--   $$\int f^n\,d\mu > \mu(\Omega)c^n.$$
--   A clock-admission application must supply the spectral measure and the strict moment inequality.
-- source:
--   Spectral criterion for the clock window in Chandrasekaran (2026), https://arxiv.org/html/2611.34924v1#S5.E2

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.CDF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open MeasureTheory Set Filter

theorem NullConeAreaBand.positive_mass_iff_moment_margin
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ}
    (hf : Measurable f) (hunit : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    {c : ℝ} (hc : 0 ≤ c) :
    μ {x | c < f x} ≠ 0 ↔
      ∃ n : ℕ, μ.real univ * c ^ n < ∫ x, f x ^ n ∂μ := by sorry
