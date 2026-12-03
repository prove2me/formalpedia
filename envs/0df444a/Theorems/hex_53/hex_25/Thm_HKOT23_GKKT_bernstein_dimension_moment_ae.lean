-- Prove2me | Theorems.hex_53.hex_25.Thm_HKOT23_GKKT_bernstein_dimension_moment_ae
-- name    : HKOT23.GKKT.bernstein_dimension_moment_ae
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:05:17.105163+00:00
-- url     : https://prove2.me/theorems/532572b9-cd4e-54bc-90c2-f125767d7c8e
-- title:
--   Even moments from a Bernstein tail with a dimension prefactor
-- statement:
--   Let $(\Omega,\mu)$ be a probability space and let $R:\Omega\to[0,\infty)$ be measurable and bounded above almost everywhere by a real constant $B$. Let $n,p\in\mathbb N$ with $n\ge1$ and $p\le n$, and let $a\ge320n$. Suppose that for every $r\ge0$,
--   $$\mu\{R>r\}\le81^n\exp\bigl(-a\min(r^2,r)\bigr).$$
--
--   Then
--   $$\int_\Omega R^{2p}\,d\mu\le2\left(\frac{320n}{a}\right)^p.$$
--
--   This converts a dimension-dependent concentration tail into a usable even-moment bound.
-- source:
--   Local Lean source: `Solutions/HKOT23AEMomentBounds.lean`, lines 9–38 (module `Solutions.HKOT23AEMomentBounds`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

import Mathlib
import Theorems.hex_a3.hex_ea.Thm_HKOT23_GKKT_bernstein_dimension_moment
set_option autoImplicit false
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.bernstein_dimension_moment_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Ω → ℝ) (hR : ∀ x, 0 ≤ R x) (hRm : Measurable R)
    (B : ℝ) (hB : ∀ᵐ x ∂μ, R x ≤ B) (n p : ℕ) (hn : 0 < n) (hp : p ≤ n)
    (a : ℝ) (ha : 320*(n:ℝ) ≤ a)
    (htail : ∀ r : ℝ, 0 ≤ r → μ.real {x | r < R x} ≤
      (81:ℝ)^n*Real.exp (-a*min (r^2) r)) :
    (∫ x, (R x)^(2*p) ∂μ) ≤ 2*(320*(n:ℝ)/a)^p := by sorry
