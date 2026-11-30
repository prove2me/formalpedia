-- Prove2me | Theorems.hex_50.hex_33.Thm_KRS2010_lemma22
-- name    : KRS2010.lemma22
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T22:32:39.015117+00:00
-- url     : https://prove2.me/theorems/50338f0e-24ae-54d7-ad8b-3a9539606a99
-- title:
--   Lemma 2.2: convex potential density of a subordinator
-- statement:
--   Let $Y$ be a subordinator with drift $d\ge0$, killed at an independent exponential time of rate $\eta\ge0$, with no killing when $\eta=0$. Let its Lévy measure $\nu$ have a nonnegative log-convex density $p$ on $(0,\infty)$. Assume the Laplace exponent and increment transform agree with the killed Lévy triplet. Let $U$ be the undiscounted occupation measure before killing. Then the restriction of $U$ to $(0,\infty)$ has a nonnegative nonincreasing convex density $u$. If $d>0$, this density can be chosen continuously differentiable on $(0,\infty)$.
-- source:
--   Kyprianou, Rivero and Song (2010), J. Theor. Probab. 23, 547–564, DOI:10.1007/s10959-009-0220-z. https://rsong.web.illinois.edu/pages/scale.pdf p. 553, 561–562, Lemma 2.2: convex potential density of a subordinator.

import Definitions.hex_b6.hex_df.Def_KRS2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem KRS2010.lemma22
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ≥0 → Ω → ℝ) (death : Ω → WithTop ℝ≥0)
    (η d : ℝ) (ν U : Measure ℝ) (φ p : ℝ → ℝ)
    (hKilled : Kyprianou.Ch05.IsKilledSubordinator P Y death η)
    (hTriplet : Kyprianou.Ch05.IsKilledLaplaceTriplet η d ν φ)
    (hLaplace : ∀ (t : ℝ≥0) (θ : ℝ), 0 ≤ θ →
      (∫ ω, Real.exp (-θ * Y t ω) ∂P) =
        Real.exp (-(t : ℝ) * (φ θ - η)))
    (hPotential : Kyprianou.Ch05.IsKilledPotential P Y death 0 U)
    (hp : KRS2010.PositiveDensity ν p)
    (hlc : KRS2010.LogConvexPositive p) :
    ∃ u : ℝ → ℝ,
      Measurable (fun z : ℝ => if 0 < z then u z else 0) ∧
      (∀ x > (0 : ℝ), 0 ≤ u x) ∧
      U.restrict (Ioi (0 : ℝ)) =
        volume.withDensity (fun z : ℝ => if 0 < z then ENNReal.ofReal (u z) else 0) ∧
      AntitoneOn u (Ioi 0) ∧ ConvexOn ℝ (Ioi 0) u ∧
      (0 < d → ContDiffOn ℝ 1 u (Ioi 0)) := by sorry
