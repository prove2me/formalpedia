-- Prove2me | Theorems.hex_d0.hex_88.Thm_ChoresWMMS_capped_price_packing
-- name    : ChoresWMMS.capped_price_packing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:14:38.089729+00:00
-- url     : https://prove2.me/theorems/d0888419-464d-555e-b0c4-c5867f7e9a44
-- title:
--   Capped dual prices admit integral packings (Lemma 4.6)
-- statement:
--   This is Lemma 4.6 (capped prices admit integral packings) of Nguyen, Elbassioni and Rothe, a step in their universal $4.1243$-WMMS upper bound.
--
--   Let $N$ be a finite set of agents with weights $w_j$ and $M$ a finite set of chores. Let $c_{ih}\ge0$ be normalized costs satisfying the **packing promise**: for every agent $i$ there is an assignment $(B^i_j)_{j\in N}$ of all chores with $c_i(B^i_j)\le w_j$ for every $j$. Fix an eligibility threshold $\rho$, dual multipliers $\lambda_i$, and prices $p_h$ satisfying the dual constraints
--   $$
--   p_h\le\lambda_i\,c_{ih}\qquad\text{whenever } c_{ih}\le\rho\,w_i .
--   $$
--   Let $u>0$, and let $a$ be any agent with $\lambda_a\le u$. Then the capped prices $z_h=\min\{p_h,\ \rho\,u\,w_a\}$ can be packed integrally into bins of capacities $u w_1,\dots,u w_n$: there is an assignment $B$ of the chores with
--   $$
--   \sum_{h\in B_j}\min\{p_h,\rho\,u\,w_a\}\ \le\ u\,w_j\qquad\text{for every } j\in N .
--   $$
--
--   In the paper, $a$ is an agent of maximum weight $\omega(u)=\max\{w_i:\lambda_i\le u\}$ among those with $\lambda_i\le u$; the statement here holds for every such agent. These packings are turned into a family of price inequalities over all thresholds $u$, which are then integrated over scales.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', Section 4.1.3, Lemma 4.6 (Capped prices admit integral packings), p. 8.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem capped_price_packing {N M : Type} [Fintype N] [DecidableEq N] [Fintype M]
    (w : N → ℝ) (c : N → M → ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (hpack : ∀ i, ∃ B : M → N, ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), c i h ≤ w j)
    (ρ : ℝ) (lam : N → ℝ) (p : M → ℝ)
    (hdual : ∀ i h, c i h ≤ ρ * w i → p h ≤ lam i * c i h)
    (u : ℝ) (hu : 0 < u) (a : N) (ha : lam a ≤ u) :
    ∃ B : M → N, ∀ j,
      ∑ h ∈ univ.filter (fun h => B h = j), min (p h) (ρ * u * w a) ≤ u * w j := by sorry

end ChoresWMMS
