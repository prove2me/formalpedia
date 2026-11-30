-- Prove2me | Theorems.hex_b6.hex_45.Thm_RobustOpt2009_RobustMDP_RobustDP_kl_models_zero_radius
-- name    : RobustOpt2009.RobustMDP.RobustDP.kl_models_zero_radius
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:48:30.639158+00:00
-- url     : https://prove2.me/theorems/b6450c12-8e6e-510f-af48-730ca39b9b2c
-- title:
--   Likelihood and entropy uncertainty sets with zero radius are the singleton {q}
-- statement:
--   At uncertainty level $\rho=0$, the likelihood model (c) and the entropy model (d) of Section 13.2.1 both collapse to the singleton $\{q\}$. Robust control with zero uncertainty level therefore reduces to the nominal problem with transition law $q$.
--
--   Let $q\in\Delta_n$ be a reference distribution with $q(j)>0$ for all $j$. Then
--
--   1. **Likelihood model** (13.2.1):
--   $$
--   \Big\{p\in\Delta_n,\ p>0:\ L(p)=\sum_{j}q(j)\ln\frac{q(j)}{p(j)}\le0\Big\}=\{q\};
--   $$
--   2. **Entropy model:**
--   $$
--   \Big\{p\in\Delta_n:\ D(p\|q)=\sum_{j}p(j)\ln\frac{p(j)}{q(j)}\le0\Big\}=\{q\},
--   $$
--   with the convention $0\ln0=0$.
--
--   The first item is the remark after (13.2.1): "when $\rho=0$, the set $\mathcal P(\rho)$ becomes the singleton $\{q\}$". The second is its analogue for the entropy model, which the text describes as mirroring the likelihood model. Combined with the singleton case of the robust recursion, the robust value at $\rho=0$ is the nominal dynamic-programming value under $q$.
--
--   **Formalization Note.** $L(p)=+\infty$ when some $p(j)=0$, so the likelihood model's domain is the open simplex. Lean's convention $\ln0=0$ would otherwise give such $p$ a finite value, so the likelihood set states $p>0$ explicitly.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2.1, item (c) likelihood model (13.2.1) ('when rho = 0, the set P(rho) becomes the singleton {q}') and item (d) entropy model, pp. 347-348. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem kl_models_zero_radius {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) :
    {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, q j * Real.log (q j / p j) ≤ 0 ∧
        ∀ j, 0 < p j} = {q} ∧
    {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / q j) ≤ 0} = {q} := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
