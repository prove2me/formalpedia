-- Prove2me | Theorems.hex_96.hex_96.Thm_ChoresWMMS_lp_rounding_wmms_guarantee
-- name    : ChoresWMMS.lp_rounding_wmms_guarantee
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:11:18.630314+00:00
-- url     : https://prove2.me/theorems/9696f39e-3e6c-5dca-9fa2-a401060b6b90
-- title:
--   Rounding the assignment LP: $v_i(A_i)\le(\beta+\rho)\mu_i$
-- statement:
--   Rounding a feasible assignment LP gives an $(\beta+\rho)$-WMMS allocation.
--
--   Let $N=\{1,\dots,m\}$ be agents with weights $w_i>0$ and $M=\{1,\dots,n\}$ chores with nonnegative costs $v_i(h)$. Let $\mu_i>0$ (in the source, the weighted maximin share of agent $i$), and form the normalized costs
--   $$
--   c_i(h)=\frac{w_i\,v_i(h)}{\mu_i}.
--   $$
--   Fix $\rho\ge 0$ and $\beta$. Let $x=(x_{ih})$ be a fractional assignment with $x_{ih}\ge0$ and $\sum_i x_{ih}=1$ for every chore $h$, such that
--
--   1. (budget) $\sum_{h} c_i(h)\,x_{ih}\le \beta\,w_i$ for every agent $i$;
--   2. (eligibility) $x_{ih}>0$ implies $c_i(h)\le \rho\,w_i$.
--
--   Then there is an allocation $\sigma:M\to N$ using only supported edges such that, for every agent $i$,
--   $$
--   v_i(A_i)=\sum_{h:\ \sigma(h)=i} v_i(h)\;\le\;(\beta+\rho)\,\mu_i .
--   $$
--
--   This is the step that follows Lemma 4.9 in the source: apply the rounding lemma with $L_i=\beta w_i$ and $b_i=\rho w_i$. It gives $c_i(A_i)\le(\beta+\rho)w_i$, which in the original costs reads $v_i(A_i)\le(\beta+\rho)\mu_i$. With $\mu_i=\mathrm{WMMS}_i$ and $\beta=\beta(\rho,r)$ it yields the $\alpha(\rho,r)$-WMMS allocation of Theorem 4.2. With $\mu_i=\hat\mu_i$ an approximate share it gives eq. (19).
--
--   **Formalization Note** Agents and chores are `Fin m` and `Fin n`; the conclusion is stated for the bundles $A_i=\sigma^{-1}(i)$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 4.4, p. 10: 'Apply Theorem 4.9 with L_i = α(ρ, r)w_i and b_i = ρw_i. Then c_i(A_i) ≤ (β(ρ, r) + ρ)w_i = α(ρ, r)w_i', with the normalization c_i(h) = w_i v_i(h)/µ_i of Lemma 3.3 / eq. (19).

import Mathlib

namespace ChoresWMMS

theorem lp_rounding_wmms_guarantee {m n : ℕ} (v : Fin m → Fin n → ℝ) (w μ : Fin m → ℝ)
    (hv : ∀ i h, 0 ≤ v i h) (hw : ∀ i, 0 < w i) (hμ : ∀ i, 0 < μ i) (ρ β : ℝ) (hρ : 0 ≤ ρ)
    (x : Fin m → Fin n → ℝ) (hx0 : ∀ i h, 0 ≤ x i h) (hx1 : ∀ h, ∑ i, x i h = 1)
    (hload : ∀ i, ∑ h, (w i * v i h / μ i) * x i h ≤ β * w i)
    (helig : ∀ i h, 0 < x i h → w i * v i h / μ i ≤ ρ * w i) :
    ∃ σ : Fin n → Fin m, (∀ h, 0 < x (σ h) h) ∧
      ∀ i, ∑ h ∈ Finset.univ.filter (fun h => σ h = i), v i h ≤ (β + ρ) * μ i := by sorry

end ChoresWMMS
