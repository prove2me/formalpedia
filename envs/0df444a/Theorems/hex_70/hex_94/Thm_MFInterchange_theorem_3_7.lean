-- Prove2me | Theorems.hex_70.hex_94.Thm_MFInterchange_theorem_3_7
-- name    : MFInterchange.theorem_3_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:01.95999+00:00
-- url     : https://prove2.me/theorems/7094e3f2-e1cd-5494-9d23-285b45e6d8cb
-- title:
--   Theorem 3.7 — static phase diagram: global maximizers of $F_\beta$ on $\Delta^\downarrow_d$ for $\beta<,=,>\beta_c(d)$; first-order transition
-- statement:
--   For $d\ge3$, with $F_\beta(x)=\frac\beta2\sum x_i^2-\sum x_i\log x_i$ on $\Delta^\downarrow_d=\{x_1\ge\dots\ge x_d\ge0,\sum x_i=1\}$, $u=(1/d,\dots,1/d)$, $x_r=(r,1,\dots,1)/(r+d-1)$, $x_c=x_{(d-1)^2}=(\frac{d-1}d,\frac1{d(d-1)},\dots)$ and $\beta_d(r)=\frac{r+d-1}{r-1}\log r$: (i) for $0<\beta<\beta_c(d)$ the set of global maximizers of $F_\beta$ on $\Delta^\downarrow_d$ is $\{u\}$; (ii) at $\beta=\beta_c(d)$ it is $\{u,x_c\}$, and $u\ne x_c$; (iii) for $\beta>\beta_c(d)$ there is $r_\beta>1$ with $\beta_d(r_\beta)=\beta$ and $r'\le r_\beta$ for every $r'>1$ with $\beta_d(r')=\beta$ (the solution on the increasing branch), the set of global maximizers is $\{x_{r_\beta}\}$, and for $\beta\ge d$ the set of local maximizers on $\Delta^\downarrow_d$ is also $\{x_{r_\beta}\}$; (iv) (first order) for every $\varepsilon>0$ there is $\delta>0$ such that for $\beta_c(d)<\beta<\beta_c(d)+\delta$ every global maximizer has largest coordinate within $\varepsilon$ of $(d-1)/d$, while by (i) it equals $1/d$ for $\beta<\beta_c(d)$.
--
--   Differences from the source:
--   - reading: r_β "the solution of β = β_d(r) on the increasing branch of β_d" → the largest r > 1 with β_d(r) = β; reason: β_d decreases on (1, r*) and increases strictly on (r*, ∞) (C.55); a solution on the increasing branch exceeds every solution on the decreasing one
--   - reading: "the largest coordinate of the global maximizer jumps discontinuously from 1/d to (d−1)/d" → the largest coordinate is 1/d for β < β_c (clause (i)) and tends to (d−1)/d as β ↓ β_c (clause (iv)); reason: the jump stated as the two one-sided values; (d−1)/d ≠ 1/d for d ≥ 3
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Theorem 3.7, p. 16

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Theorem 3.7** (arXiv:2610.01987v2, pp. 16–17). For `d ≥ 3`: (i) for `0 < β < β_c(d)` the unique
global maximizer of `F_β` on `Δ↓_d` is `u`; (ii) at `β = β_c(d)` the global maximizers are exactly
`u` and `x_c`; (iii) for `β > β_c(d)` the unique global maximizer is `x_{r_β}`, `r_β` the solution of
`β = β_d(r)` on the increasing branch (the largest solution), and for `β ≥ d` it is also the only
local maximizer; (iv) the largest coordinate of the global maximizer tends to `(d−1)/d` as `β ↓ β_c(d)`
(it is `1/d` below `β_c(d)`), so the transition is first order. -/
theorem theorem_3_7 (d : ℕ) (hd : 3 ≤ d) :
    (∀ β : ℝ, 0 < β → β < βc d → globalMaxSet d β = {unif d}) ∧
    (globalMaxSet d (βc d) = {unif d, xc d} ∧ unif d ≠ xc d) ∧
    (∀ β : ℝ, βc d < β → ∃ r : ℝ, 1 < r ∧ βd d r = β ∧ (∀ r' : ℝ, 1 < r' → βd d r' = β → r' ≤ r) ∧
      globalMaxSet d β = {xr d r} ∧ ((d : ℝ) ≤ β → localMaxSet d β = {xr d r})) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, βc d < β → β < βc d + δ →
      ∀ x ∈ globalMaxSet d β, |x ⟨0, by omega⟩ - ((d : ℝ) - 1) / d| < ε) := by sorry

end MFInterchange
