-- Prove2me | Theorems.hex_89.hex_1c.Thm_HKOT23_GKKT_scaled_envelope_moment
-- name    : HKOT23.GKKT.scaled_envelope_moment
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:19:24.126161+00:00
-- url     : https://prove2.me/theorems/891cd24b-3d8e-55af-b041-be4a44e59d96
-- title:
--   Even moments from a scaled exponential envelope
-- statement:
--   Let $\mu$ be a probability measure and $R,Z$ nonnegative real functions, with $R$ measurable and $e^{Z/512}$ integrable. Let $n,p\in\mathbb N$ satisfy $n>0$ and $p\le n$, and let $0\le\alpha\le1$. Assume, pointwise,
--   $$\min(R^2,R)\le\alpha\left(1+\frac{Z}{1280n}\right),\qquad\int e^{Z/512}\,d\mu\le2.$$
--   Then
--   $$\int R^{2p}\,d\mu\le2\alpha^p.$$
--
--   This is the envelope-to-moment step used to turn Bernstein tails into polynomial even-moment bounds.
-- source:
--   Local proved source: [Solutions/HKOT23TailMoments.lean, lines 165–228](/home/krivi/internship/lean/Solutions/HKOT23TailMoments.lean:165) (source module Solutions.HKOT23TailMoments). Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
set_option autoImplicit false
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open MeasureTheory Set

theorem HKOT23.GKKT.scaled_envelope_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R Z : Ω → ℝ) (hR : ∀ x, 0 ≤ R x) (hZ : ∀ x, 0 ≤ Z x)
    (hRm : Measurable R) (hIntExp : Integrable (fun x => Real.exp (Z x/512)) μ)
    (n p : ℕ) (hn : 0 < n) (hp : p ≤ n)
    (α : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (henvelope : ∀ x, min ((R x)^2) (R x) ≤ α*(1+Z x/(1280*(n : ℝ))))
    (hexp : (∫ x, Real.exp (Z x/512) ∂μ) ≤ 2) :
    (∫ x, (R x)^(2*p) ∂μ) ≤ 2*α^p := by sorry
