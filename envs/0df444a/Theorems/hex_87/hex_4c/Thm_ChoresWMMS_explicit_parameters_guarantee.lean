-- Prove2me | Theorems.hex_87.hex_4c.Thm_ChoresWMMS_explicit_parameters_guarantee
-- name    : ChoresWMMS.explicit_parameters_guarantee
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:30:50.090633+00:00
-- url     : https://prove2.me/theorems/874c4121-56c9-528b-b816-9815ab024523
-- title:
--   Explicit parameters $\rho=\frac{689}{625}$, $r=\frac{15109}{5000}$, $\hat\beta=\frac{604367}{200000}$, $\delta=10^{-6}$ give $4.12424$ (eqs. (19)–(21))
-- statement:
--   These are the explicit rational parameters behind the polynomial-time $4.12424$-WMMS guarantee.
--
--   Take
--   $$
--   \rho=\frac{689}{625},\qquad r=\frac{15109}{5000},\qquad \hat\beta=\frac{604367}{200000},\qquad \delta=10^{-6},
--   $$
--   and let $\beta(\rho,r)=\dfrac{1+\ln(r/\rho)}{(1+\ln\rho)/\rho-1/r}$ be the fractional budget of Theorem 4.8. Then:
--
--   1. $\beta(\rho,r)<\hat\beta$;
--   2. $(\hat\beta+\rho)(1+\delta)=\dfrac{824847824847}{200000000000}=4.124239124235$;
--   3. $4.124239124235<4.12424$;
--   4. (**Rounding transfer, eq. (19)**) let $I$ be a valid instance, and let $\hat\mu_i>0$ be share estimates with $\mathrm{WMMS}_i\le\hat\mu_i\le(1+\delta)\,\mathrm{WMMS}_i$. If an allocation $A$ satisfies
--   $$
--   \sum_{h\in A_i}\frac{w_i\,v_i(h)}{\hat\mu_i}\le(\hat\beta+\rho)\,w_i\qquad\text{for every agent } i,
--   $$
--   then $A$ is $4.12424$-WMMS, i.e. $v_i(A_i)\le 4.12424\cdot\mathrm{WMMS}_i$.
--
--   Item 1 is the claim "$\alpha(\rho,r)<\hat\alpha$" established in the source by exact logarithm enclosures. Items 2–3 are eq. (21). In the algorithm, the LP is solved with the estimated normalized costs $\hat c_{ih}=w_iv_i(h)/\hat\mu_i$ and budget $\hat\beta w_i$. Rounding then adds at most $\rho w_i$, which yields the hypothesis of item 4.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', arXiv:2610.15520, Section 4.2, eqs. (18)-(21), p. 10; mission resource companion to arXiv:2510.06581v2.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem explicit_parameters_guarantee {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M] :
    (1 + Real.log ((15109 / 5000 : ℝ) / (689 / 625))) /
        ((1 + Real.log (689 / 625 : ℝ)) / (689 / 625) - 1 / (15109 / 5000)) < 604367 / 200000 ∧
    ((604367 / 200000 : ℝ) + 689 / 625) * (1 + 1 / 10 ^ 6) = 824847824847 / 200000000000 ∧
    (824847824847 / 200000000000 : ℝ) < 4.12424 ∧
    ∀ (I : Instance N M) (μ : N → ℝ) (A : M → N), I.Valid →
      (∀ i, WMMS I i ≤ μ i ∧ μ i ≤ (1 + 1 / 10 ^ 6) * WMMS I i) → (∀ i, 0 < μ i) →
      (∀ i, ∑ h ∈ bundle A i, I.w i * I.v i h / μ i ≤ (604367 / 200000 + 689 / 625) * I.w i) →
      IsApproxWMMS I 4.12424 A := by sorry

end ChoresWMMS
