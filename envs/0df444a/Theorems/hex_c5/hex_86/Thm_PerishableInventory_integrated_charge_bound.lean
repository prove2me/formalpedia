-- Prove2me | Theorems.hex_c5.hex_86.Thm_PerishableInventory_integrated_charge_bound
-- name    : PerishableInventory.integrated_charge_bound
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T18:51:34.788636+00:00
-- url     : https://prove2.me/theorems/c586adf2-3e31-52c0-b543-0e6574ef3ebd
-- title:
--   Eq. (B.5): the integrated charge bound $\int_x^1G\le Q\,\psi(x)$
-- statement:
--   Let $0<x<1$, let $G\ge0$ be integrable on $[0,1]$, and let $A$ be continuous and convex on $(0,1]$, with $A(u)\ge u$ there and right derivative $A'(u)$ at every $u\in(0,1)$. Suppose that for $0<u<1$ and $u\le v\le1$,
--
--   $$A(u)\,G(v)+A'(u)\int_u^vG(a)\,da\le Q .$$
--
--   Then
--
--   $$\int_x^1G(v)\,dv\le Q\,\psi(x),\qquad \psi(x)=e(1-x)\,x^{x/(1-x)} .$$
--
--   This is the deterministic inequality (B.7) in the proof of Theorem 1 of the source paper, which turns the joint charge (B.6) into a bound on the average saving; there $Q\psi(x)=Q\max_{K\ge1}\int_x^1Ke^{1-Kv}dv$. The paper bounds the tail integral by $Q(1-e^{-a(1-u)})/(aA(u))$ whenever $0<a\le A'(u)/A(u)$ (eq. (B.8)), chooses $t$ maximizing $\min\{A'(u)/A(u),1/u\}$ on $[x,1]$, shows $A(v)\ge e^{Kv-1}/K$ on $[x,1/K]$ for the maximum value $K$, and maximizes $e^{1-Kx}-e^{1-K}$ over $K$.
--
--   **Formalization Note** The integrals are interval integrals, the right derivative is `HasDerivWithinAt A (A' u) (Set.Ici u) u`, and the power is `Real.rpow`.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, arXiv:2612.23335 (https://arxiv.org/abs/2612.23335), Online Appendix B.1, proof of Theorem 1, Step 3, eqs. (B.7) and (B.8), pp. ec10-ec12.

import Mathlib

namespace PerishableInventory

theorem integrated_charge_bound (G A A' : ℝ → ℝ) (Q x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hG : ∀ v, 0 ≤ G v) (hGi : IntervalIntegrable G MeasureTheory.volume 0 1)
    (hAu : ∀ u ∈ Set.Ioc (0 : ℝ) 1, u ≤ A u)
    (hAc : ContinuousOn A (Set.Ioc 0 1)) (hAv : ConvexOn ℝ (Set.Ioc 0 1) A)
    (hA' : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt A (A' u) (Set.Ici u) u)
    (hjoint : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Icc u 1,
      A u * G v + A' u * ∫ a in u..v, G a ≤ Q) :
    ∫ v in x..1, G v ≤ Q * (Real.exp 1 * (1 - x) * x ^ (x / (1 - x))) := by sorry

end PerishableInventory
