-- Prove2me | Theorems.hex_88.hex_cf.Thm_ChoresWMMS_pointwise_price_inequality
-- name    : ChoresWMMS.pointwise_price_inequality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:20:28.110743+00:00
-- url     : https://prove2.me/theorems/88cf8508-8a2f-5011-b84f-2317a4782340
-- title:
--   Pointwise price inequality $F_s(t)-F_\rho(st)+N_s(t)\le st\,R(t)$ (eq. (13))
-- statement:
--   This is the pointwise inequality (13) in the proof of Lemma 4.7 (all-scale inequality) of Nguyen, Elbassioni and Rothe.
--
--   **Setting.** Agents $N$ have positive weights $w_j$. Normalized costs $c_{ih}\ge0$ satisfy the packing promise: for each $i$ some assignment $B^i$ of all chores has $c_i(B^i_j)\le w_j$ for all $j$. Fix $\rho>1$, multipliers $\lambda_i$, and nonnegative prices $p_h$ with $p_h\le\lambda_ic_{ih}$ whenever $c_{ih}\le\rho w_i$. Write
--   $$
--   E(z)=\sum_h(p_h-z)^+,\qquad D(z)=|\{h:p_h>z\}|,\qquad R(t)=\sum_{j:\lambda_j>t}w_j .
--   $$
--
--   **Statement.** Let $u>0$ and $t$ be real, and let $\Omega$ bound the weights of all agents with $\lambda_j\le t$. In the paper $\Omega=\omega(t)=\max\{w_j:\lambda_j\le t\}$. Let $a$ be an agent with $\lambda_a\le u$ and $w_a\ge\Omega$; in the paper $w_a=\omega(u)$ with $u=st$, $s\ge1$. Then
--   $$
--   E(u\Omega)-E(\rho u w_a)+u\,\Omega\,D(u\Omega)\ \le\ u\,R(t).
--   $$
--
--   With $\Omega=\omega(t)$, $w_a=\omega(st)$ and $u=st$, this is exactly $F_s(t)-F_\rho(st)+N_s(t)\le st\,R(t)$. Integrating it against $dt/t$ and then over scales yields the multiscale fractional bound and the universal $4.1243$-WMMS guarantee.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', Section 4.1.4, proof of Lemma 4.7, eq. (13), pp. 8-9 (with definitions (9), (11)).

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem pointwise_price_inequality {N M : Type} [Fintype N] [DecidableEq N] [Fintype M]
    (w : N → ℝ) (hw : ∀ i, 0 < w i) (c : N → M → ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (hpack : ∀ i, ∃ B : M → N, ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), c i h ≤ w j)
    (ρ : ℝ) (hρ : 1 < ρ) (lam : N → ℝ) (p : M → ℝ) (hp : ∀ h, 0 ≤ p h)
    (hdual : ∀ i h, c i h ≤ ρ * w i → p h ≤ lam i * c i h)
    (t u Ω : ℝ) (hu : 0 < u) (hΩ : ∀ j, lam j ≤ t → w j ≤ Ω)
    (a : N) (ha : lam a ≤ u) (haΩ : Ω ≤ w a) :
    ∑ h, max (p h - u * Ω) 0 - ∑ h, max (p h - ρ * u * w a) 0
        + u * Ω * ((univ.filter (fun h => u * Ω < p h)).card : ℝ)
      ≤ u * ∑ j ∈ univ.filter (fun j => t < lam j), w j := by sorry

end ChoresWMMS
