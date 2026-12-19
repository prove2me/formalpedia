-- Prove2me | Theorems.hex_ad.hex_c5.Thm_ChoresWMMS_packing_dual_inequality
-- name    : ChoresWMMS.packing_dual_inequality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:28:21.472477+00:00
-- url     : https://prove2.me/theorems/adc5a76e-0627-5646-a047-a80bc3a54c01
-- title:
--   Packing dual inequality: $\sum_h p_h\le 4\sum_i\lambda_i w_i$ for eligibility threshold $2w_i$
-- statement:
--   This is the key estimate behind the platform's $6$-WMMS existence proof. It is a discretized version of the dual bound of Nguyen, Elbassioni and Rothe for the WMMS assignment LP (the LP of Appendix A.2 of the mission paper, p. 29).
--
--   Let $N$ (agents) and $M$ (items) be finite, $w_i>0$ the weights, and $c_{ih}\ge0$ normalized costs. Assume each agent $i$ can **pack** all items into the weights: there is a partition $B^i=(B^i_j)_{j\in N}$ of $M$ with
--   $$
--   \sum_{h\in B^i_j}c_{ih}\le w_j\qquad\text{for all }j.
--   $$
--   (After normalizing $c_{ih}=w_iv_i(h)/\mathrm{WMMS}_i$, this is exactly a WMMS-defining partition.) Call $(i,h)$ *eligible* if $c_{ih}\le2w_i$. Let $\lambda\in\mathbb R^N_{\ge0}$ and $p\in\mathbb R^M_{\ge0}$ satisfy $p_h\le\lambda_ic_{ih}$ for every eligible pair. Then
--   $$
--   \sum_{h\in M}p_h\ \le\ 4\sum_{i\in N}\lambda_iw_i.
--   $$
--
--   Together with `ChoresWMMS.fractional_assignment_duality` (with $\beta=4$), this yields an eligible fractional allocation with load at most $4\,\mathrm{WMMS}_i$ for every agent.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores' (dual of the WMMS assignment LP, multiscale bound), discretized to a dyadic grid; context: arXiv:2510.06581v2 Appendix A.2, p. 29 (generalized assignment LP with eligibility v_i(e) <= WMMS_i).

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem packing_dual_inequality {N M : Type} [Fintype N] [Nonempty N] [DecidableEq N] [Fintype M]
    (w : N → ℝ) (hw : ∀ i, 0 < w i) (c : N → M → ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (hpack : ∀ i, ∃ B : M → N, ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), c i h ≤ w j)
    (lam : N → ℝ) (hlam : ∀ i, 0 ≤ lam i) (p : M → ℝ) (hp : ∀ h, 0 ≤ p h)
    (hdual : ∀ i h, c i h ≤ 2 * w i → p h ≤ lam i * c i h) :
    ∑ h, p h ≤ 4 * ∑ i, lam i * w i := by sorry

end ChoresWMMS
