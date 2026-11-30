-- Prove2me | Theorems.hex_71.hex_a9.Thm_PrescAnalytics_KNN_blkGood_eventually
-- name    : PrescAnalytics.KNN.blkGood_eventually
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:39:12.897206+00:00
-- url     : https://prove2.me/theorems/71a93a8e-fc1b-46d1-ad66-6f232a46b5ea
-- title:
--   Borel–Cantelli for the Etemadi blocks: almost surely every large block is good
-- statement:
--   Let $(x^i,y^i)_{i\ge0}$ be i.i.d. with law $\mu$, $g\ge0$ measurable with $E g(Y)<\infty$, $C>0$, $0<\delta<1$, $\alpha>1$, $\varepsilon>0$, and fix a query point $x$ with $\sum_j b_j(x)<\infty$ (the Chebyshev bounds of the blocks). Then almost surely, for all large $j$, block $j$ is good:
--
--   1. at least $K_j$ of the samples $i<n_j$ lie below the block threshold $(r_j(x),t_j(x))$;
--   2. every sample $i<n_{j+1}$ below the threshold has $g(y^i)\le K_j$;
--   3. $\displaystyle\sum_{i<n_{j+1}} g(y^i)\,\mathbb I[\text{sample } i \text{ below the threshold}]<E W_j+\varepsilon K_j$, where $E W_j$ is the expectation of this sum.
--
--   Item 1 follows from Chebyshev's inequality since the expected count is at least $(1+\varepsilon)K_j$; items 2–3 from the union bound and Chebyshev's inequality for the truncated sum, whose bounds are summed in $b_j(x)$; then Borel–Cantelli.
-- source:
--   Walk (2010), Theorem 5, p. 24 (Etemadi's argument with Chebyshev's inequality and Borel–Cantelli)

import Mathlib
import Definitions.hex_3c.hex_aa.Def_PrescAnalytics_KNN_WalkBlocks

open MeasureTheory ProbabilityTheory Filter Topology
namespace PrescAnalytics.KNN

theorem blkGood_eventually
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsProbabilityMeasure μ]
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (hS_meas : ∀ i, Measurable (S i)) (hS_indep : iIndepFun S P)
    (hS_law : ∀ i, P.map (S i) = μ)
    (C δ α ε : ℝ) (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 1 < α) (hε : 0 < ε)
    (g : EuclideanSpace ℝ (Fin dy) → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_int : Integrable (fun p => g p.2) μ) (x : EuclideanSpace ℝ (Fin dx))
    (hsum : Summable (fun j => blkBad μ g C δ α ε x j)) :
    ∀ᵐ ω ∂P, ∀ᶠ j in atTop, BlkGood μ S g C δ α ε x j ω := by sorry

end PrescAnalytics.KNN
