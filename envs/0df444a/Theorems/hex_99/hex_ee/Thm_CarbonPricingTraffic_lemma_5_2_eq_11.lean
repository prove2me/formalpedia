-- Prove2me | Theorems.hex_99.hex_ee.Thm_CarbonPricingTraffic_lemma_5_2_eq_11
-- name    : CarbonPricingTraffic.lemma_5_2_eq_11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:02:03.520801+00:00
-- url     : https://prove2.me/theorems/99ee1131-579f-5755-87c0-4079755da736
-- title:
--   Lemma 5.2, equation (11): $\int_0^x c^\lambda_e=\min\sum_k q^\lambda_{e,k}(y_k)$
-- statement:
--   Let $G=(V,E)$ be a Section 5 network whose edge travel times $\tau_e$ are continuous, strictly increasing and piecewise affine: $\tau_e(z)=a_{e,k}z+b_{e,k}$ for $\sigma_{e,k}\le z\le\sigma_{e,k+1}$, with breakpoints $0=\sigma_{e,0}<\sigma_{e,1}<\dots<\sigma_{e,K}<\sigma_{e,K+1}=\infty$. Let $c^\lambda_e=\tau_e+g_e\lambda$ be the priced cost at a price $\lambda\ge0$. Write $u_{e,k}=\sigma_{e,k+1}-\sigma_{e,k}$ for the segment capacities ($k<K$) and
--   $$
--   q^\lambda_{e,k}(y)=\frac{a_{e,k}}{2}y^2+c^\lambda_e(\sigma_{e,k})\,y .
--   $$
--
--   **Claim (equation (11)).** For every edge $e$ and every total load $x\ge0$,
--   $$
--   \int_0^x c^\lambda_e(z)\,\mathrm dz=\min\Big\{\sum_{k=0}^K q^\lambda_{e,k}(y_k)\ \Big|\ \sum_{k=0}^K y_k=x,\ 0\le y_k\le u_{e,k}\ (k<K),\ y_K\ge0\Big\},
--   $$
--   and the minimum is attained.
--
--   So the edge's contribution to the Beckmann potential equals the cheapest way to split its load over the affine pieces of $c^\lambda_e$. This is the key step showing that the program $(\mathrm{QP}_\lambda)$ minimizes the Beckmann potential.
--
--   **Formalization Note.** The minimum is stated as `IsLeast` of the set of attainable values; `segCap` and `segCost` are $u_{e,k}$ and $q^\lambda_{e,k}$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Lemma 5.2, p. 28, equation (11)

import Mathlib
import Definitions.hex_9b.hex_21.Def_CarbonPricingTraffic_SegmentQP

namespace CarbonPricingTraffic

/-- Equation (11) in the proof of Lemma 5.2 (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, p. 28): for every edge `e` and every total load
`x ≥ 0`, `∫_0^x c^λ_e(t) dt` is the minimum of `∑_k q^λ_{e,k}(y_k)` over all splittings
`∑_k y_k = x`, `0 ≤ y_k ≤ u_{e,k}` (`k < K`), `y_K ≥ 0`. -/
theorem lemma_5_2_eq_11 (N : PANetwork) (hN : N.WellFormed) (t : ℝ) (ht : 0 ≤ t) (e : Fin N.nE)
    (x : ℝ) (hx : 0 ≤ x) :
    IsLeast {v : ℝ | ∃ y : Fin (N.K + 1) → ℝ, ∑ k, y k = x ∧ (∀ k, 0 ≤ y k) ∧
        (∀ k : Fin N.K, y k.castSucc ≤ N.segCap e k) ∧ v = ∑ k, N.segCost t e k (y k)}
      (∫ z in (0 : ℝ)..x, N.edgeCost e t z) := by sorry

end CarbonPricingTraffic
