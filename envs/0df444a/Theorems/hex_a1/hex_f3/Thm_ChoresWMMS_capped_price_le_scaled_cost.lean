-- Prove2me | Theorems.hex_a1.hex_f3.Thm_ChoresWMMS_capped_price_le_scaled_cost
-- name    : ChoresWMMS.capped_price_le_scaled_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:08:56.92954+00:00
-- url     : https://prove2.me/theorems/a1f3562d-252c-5765-99e2-fe37ebb091b9
-- title:
--   Capped price $\min\{p_h,\rho u w_a\}\le u\,c_{ah}$ (Lemma 4.6)
-- statement:
--   Capped prices are dominated by scaled costs (proof of Lemma 4.6).
--
--   Fix a threshold $u>0$, an agent $a$ with weight $w_a$ and dual multiplier $\lambda_a\le u$, and a chore $h$ with normalized cost $c_{ah}\ge0$ and price $p_h$. Assume the dual constraint (4) on the eligible edge: if $(a,h)\in E_\rho$, i.e. $c_{ah}\le\rho w_a$, then $p_h\le\lambda_ac_{ah}$. Then the capped price satisfies
--   $$
--   z_h=\min\{p_h,\ \rho\,u\,w_a\}\;\le\;u\,c_{ah}.
--   $$
--
--   In Lemma 4.6 the agent $a$ is chosen with $w_a=\omega(u)$ and $\lambda_a\le u$. The inequality, valid "for all chores, including those not eligible for agent $a$", lets the capped sizes $z_h(u)$ be packed into the bins of agent $a$'s row packing with capacities $uw_1,\dots,uw_n$.
--
--   **Formalization Note** All quantities are real numbers; eligibility of $(a,h)$ is the condition $c_{ah}\le\rho w_a$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), proof of Lemma 4.6, p. 8: 'Choose agent a with w_a = ω(u) and λ_a ≤ u. If (a, h) is eligible, then p_h ≤ λ_a c_ah ≤ u c_ah. Otherwise, u c_ah > ρ u w_a. Thus z_h(u) ≤ u c_ah for all chores, including those not eligible for agent a.'

import Mathlib

namespace ChoresWMMS

theorem capped_price_le_scaled_cost (ρ u wa lama cah ph : ℝ) (hu : 0 < u) (hlam : lama ≤ u)
    (hc : 0 ≤ cah) (hdual : cah ≤ ρ * wa → ph ≤ lama * cah) :
    min ph (ρ * u * wa) ≤ u * cah := by sorry

end ChoresWMMS
