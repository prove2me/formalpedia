-- Prove2me | Theorems.hex_7d.hex_4f.Thm_ChoresWMMS_all_scale_inequality
-- name    : ChoresWMMS.all_scale_inequality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:11:06.37657+00:00
-- url     : https://prove2.me/theorems/7d4fa24c-75cc-51dd-b9e7-1ea4508bae10
-- title:
--   All-scale inequality: $P\ln s+J(s)-\int_\rho^s J(q)\,dq/q\le sW$ (Lemma 4.7)
-- statement:
--   This is Lemma 4.7 (the all-scale inequality) of the multiscale analysis of weighted maximin shares for chores.
--
--   **Setting.** Let $N$ be a finite nonempty set of agents with weights $w_i>0$, and $M$ a finite set of chores with normalized costs $c_{ih}\ge0$. The costs satisfy the *packing promise*: for every row $i$ there is an integral assignment $B$ of the chores with $\sum_{h:B(h)=j}c_{ih}\le w_j$ for all $j$. Fix an eligibility threshold $\rho>1$.
--
--   **Dual pair.** Let $\lambda_i\ge0$ and $p_h\ge0$ be a feasible dual pair: $p_h\le\lambda_ic_{ih}$ whenever $c_{ih}\le\rho w_i$. Write $P=\sum_hp_h$ and $W=\sum_i\lambda_iw_i$.
--
--   **Profiles.** Let $\omega(t)=\max\{w_i:\lambda_i\le t\}$ (with $\max\emptyset=0$), $E(z)=\sum_h(p_h-z)^+$ and $D(z)=|\{h:p_h>z\}|$. For a scale $q>0$ put
--   $$
--   N_q(t)=qt\omega(t)\,D(qt\omega(t)),\qquad J(q)=\int_0^\infty N_q(t)\,\frac{dt}{t}.
--   $$
--
--   **Claim.** For every $s\ge1$,
--   $$
--   P\ln s+J(s)-\int_\rho^s\frac{J(q)}{q}\,dq\;\le\;sW ,
--   $$
--   where the integral has its usual orientation when $s<\rho$.
--
--   This inequality holds at every scale $s$. Dividing it by $s^2$ and integrating over $s\in[\rho,r]$ makes the correction terms cancel. That gives the multiscale fractional bound (Theorem 4.8) and hence the improved existential WMMS guarantee.
--
--   **Formalization Note** The statement is in $[0,\infty]$-valued integrals (`lintegral`), so that $J(q)$ need not be assumed finite. The correction term is moved to the side where it is nonnegative. The form proved is
--   $$
--   P\ln s+J(s)+\int_{(s,\rho]}\frac{J(q)}{q}\,dq\;\le\;sW+\int_{(\rho,s]}\frac{J(q)}{q}\,dq ,
--   $$
--   where exactly one of the two scale intervals is nonempty (or both are empty when $s=\rho$). $\omega$ and $J$ are given as functions together with their defining equations.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', arXiv:2610.15520, Section 4.1.4, Lemma 4.7 (All-scale inequality), eq. (12), with (9)-(11) and (13)-(15), pp. 8-9; mission resource companion to arXiv:2510.06581v2.

import Mathlib

namespace ChoresWMMS

open Finset MeasureTheory Set

theorem all_scale_inequality {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    (w : N → ℝ) (hw : ∀ i, 0 < w i) (c : N → M → ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (hpack : ∀ i, ∃ B : M → N, ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), c i h ≤ w j)
    (ρ : ℝ) (hρ : 1 < ρ) (lam : N → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (p : M → ℝ) (hp : ∀ h, 0 ≤ p h)
    (hdual : ∀ i h, c i h ≤ ρ * w i → p h ≤ lam i * c i h)
    (ω : ℝ → ℝ) (hω : ∀ t, ω t = if h : (univ.filter fun i => lam i ≤ t).Nonempty then
      (univ.filter fun i => lam i ≤ t).sup' h w else 0)
    (J : ℝ → ENNReal) (hJ : ∀ q, J q = ∫⁻ t in Ioi 0, ENNReal.ofReal
      (q * (t * ω t) * ((univ.filter fun h => q * (t * ω t) < p h).card : ℝ) / t))
    (s : ℝ) (hs : 1 ≤ s) :
    ENNReal.ofReal ((∑ h, p h) * Real.log s) + J s +
        ∫⁻ q in Ioc s ρ, ENNReal.ofReal (1 / q) * J q ≤
      ENNReal.ofReal (s * ∑ i, lam i * w i) + ∫⁻ q in Ioc ρ s, ENNReal.ofReal (1 / q) * J q := by sorry

end ChoresWMMS
