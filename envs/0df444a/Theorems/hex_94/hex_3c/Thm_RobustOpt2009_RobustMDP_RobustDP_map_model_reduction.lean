-- Prove2me | Theorems.hex_94.hex_3c.Thm_RobustOpt2009_RobustMDP_RobustDP_map_model_reduction
-- name    : RobustOpt2009.RobustMDP.RobustDP.map_model_reduction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:48:35.654559+00:00
-- url     : https://prove2.me/theorems/943c16fd-80e3-44c6-b6f3-9360f8192f80
-- title:
--   MAP uncertainty model with Dirichlet prior vs. the likelihood model (shift by $\ln K$)
-- statement:
--   This lemma relates the Maximum A Posteriori (MAP) uncertainty model with a Dirichlet prior to the likelihood model (13.2.1). With the non-informative prior ($\alpha_j=1$), the MAP model is the likelihood model with radius shifted by $\ln K$. For any prior with $\alpha_j\ge1$, the MAP set is contained in that shifted likelihood set.
--
--   Let $q\in\mathbb R^n$ be the reference vector, and write the likelihood model with radius $r$ as
--
--   $$
--   \mathcal P_{\rm L}(r)=\Big\{p\in\Delta_n,\ p>0:\ L(p)=\sum_jq(j)\ln\frac{q(j)}{p(j)}\le r\Big\}.
--   $$
--
--   Take the Dirichlet prior $g_{\rm prior}(p)=K\prod_jp(j)^{\alpha_j-1}$ with normalizing constant $K>0$. For $\rho\in\mathbb R$, the MAP model is
--
--   $$
--   \mathcal P_{\rm MAP}(\rho)=\big\{p\in\Delta_n,\ p>0:\ L(p)-\ln g_{\rm prior}(p)\le\rho\big\}.
--   $$
--
--   Then:
--
--   1. if $\alpha_j=1$ for all $j$ (the uniform, "non-informative" prior), $\mathcal P_{\rm MAP}(\rho)=\mathcal P_{\rm L}(\rho+\ln K)$;
--   2. if $\alpha_j\ge1$ for all $j$, $\mathcal P_{\rm MAP}(\rho)\subseteq\mathcal P_{\rm L}(\rho+\ln K)$.
--
--   Item 1 makes precise the remark in Section 13.2.1 that with the non-informative prior the MAP model, "up to a shift in $\rho$, reduces to the likelihood model"; the shift is $\ln K$. Item 2 shows that a more informative prior only shrinks the uncertainty set. Hence the robust value of the MAP model is at most that of the likelihood model with radius $\rho+\ln K$, by monotonicity of the robust value in the uncertainty sets.
--
--   **Formalization Note.** Powers $p(j)^{\alpha_j-1}$ are real powers (`Real.rpow`). As in the likelihood model, $p>0$ is required because $L$ is infinite on the boundary of the simplex.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2.1 'Uncertainty Models', item (c): likelihood model (13.2.1) and the Maximum A Posteriori (MAP) model with Dirichlet prior g_prior(p) = K prod_j p(j)^(alpha_j - 1); 'Choosing alpha_j = 1 ... the MAP model, up to a shift in rho, reduces to the likelihood model', pp. 347-348. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem map_model_reduction {n : ℕ} (q : Fin n → ℝ) (K ρ : ℝ) (hK : 0 < K) (α : Fin n → ℝ) :
    let Lik : ℝ → Set (Fin n → ℝ) := fun r => {p | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
      ∑ j, q j * Real.log (q j / p j) ≤ r}
    let MAP : Set (Fin n → ℝ) := {p | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
      ∑ j, q j * Real.log (q j / p j) - Real.log (K * ∏ j, p j ^ (α j - 1)) ≤ ρ}
    ((∀ j, α j = 1) → MAP = Lik (ρ + Real.log K)) ∧
      ((∀ j, 1 ≤ α j) → MAP ⊆ Lik (ρ + Real.log K)) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
