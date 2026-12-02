-- Prove2me | Theorems.hex_56.hex_64.Thm_HKOT23_GKKT_independent_sum_chernoff
-- name    : HKOT23.GKKT.independent_sum_chernoff
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:14.125937+00:00
-- url     : https://prove2.me/theorems/56643fa8-0ead-51b8-b6e6-415f4906f906
-- title:
--   Chernoff bound for an independent sum from a one-variable MGF
-- statement:
--   Let $(\Omega,\mu)$ be a probability space, let $Y:\Omega\to\mathbb R$, let $n\in\mathbb N$, and let $t,r\in\mathbb R$ with $t>0$. Assume $e^{tY}$ is integrable. For $n$ independent coordinates with common law $\mu$,
--   $$\mu^{\otimes n}\left\{x:\sum_{i=0}^{n-1}Y(x_i)\ge r\right\}\le e^{-tr}\left(\int_\Omega e^{tY}\,d\mu\right)^n.$$
--
--   This is the exponential Markov step in the scalar Bernstein argument.
-- source:
--   Local Lean source: `Solutions/HKOT23ScalarChernoff.lean`, lines 17–40 (module `Solutions.HKOT23ScalarChernoff`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

import Mathlib
set_option autoImplicit false
open MeasureTheory
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.independent_sum_chernoff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (n : ℕ)
    (t r : ℝ) (ht : 0 < t) (he : Integrable (fun ω => Real.exp (t*Y ω)) μ) :
    (Measure.pi (fun _ : Fin n => μ)).real {x | r ≤ ∑ i, Y (x i)} ≤
      Real.exp (-t*r)*(∫ ω, Real.exp (t*Y ω) ∂μ)^n := by sorry
