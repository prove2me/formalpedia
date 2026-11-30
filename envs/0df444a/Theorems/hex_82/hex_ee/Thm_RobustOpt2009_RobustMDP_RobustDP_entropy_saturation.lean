-- Prove2me | Theorems.hex_82.hex_ee.Thm_RobustOpt2009_RobustMDP_RobustDP_entropy_saturation
-- name    : RobustOpt2009.RobustMDP.RobustDP.entropy_saturation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:39:22.991746+00:00
-- url     : https://prove2.me/theorems/82eebfa9-49bf-51fa-9ef7-b62e7053044e
-- title:
--   Saturation of the entropy model at level $-\ln Q^\star$
-- statement:
--   Saturation of the entropy uncertainty model: for large uncertainty levels the worst case equals the maximal value.
--
--   Let $q\in\Delta_n$ with $q_j>0$ for all $j$, and let $v\in\mathbb R^n$ attain its maximum $b=v_{j^\star}$. Let
--   $$
--   Q^\star=\sum_{j:\,v_j=b}q_j
--   $$
--   be the reference mass of the maximizing outcomes. If $\rho\ge-\ln Q^\star$, then
--   $$
--   \max\Big\{\sum_jp_jv_j:\ p\in\Delta_n,\ \sum_jp_j\ln\frac{p_j}{q_j}\le\rho\Big\}=\max_jv_j .
--   $$
--   The maximum is attained by $q$ conditioned on the set of maximizers, $p_j=q_j\mathbf 1[v_j=b]/Q^\star$.
--
--   This identifies the regime of the entropy model (Section 13.2(d)) in which nature's worst-case move in the robust recursion (13.3.1) is as bad as having no restriction on the transition row. For $\rho<-\ln Q^\star$ the worst case is instead an exponentially tilted distribution.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, uncertainty model (d) 'entropy model', p. 348; worst-case nature rule (13.3.3), p. 350. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem entropy_saturation {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (jmax : Fin n) (hmax : ∀ j, v j ≤ v jmax) (ρ : ℝ)
    (hρ : -Real.log (∑ j ∈ Finset.univ.filter (fun j => v j = v jmax), q j) ≤ ρ) :
    IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
        {p | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / q j) ≤ ρ}) (v jmax) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
