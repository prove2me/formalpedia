-- Prove2me | Theorems.hex_a1.hex_e4.Thm_SmoothAmbEq_Gaussian_step_2_moment_bound
-- name    : SmoothAmbEq.Gaussian.step_2_moment_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:34:01.267041+00:00
-- url     : https://prove2.me/theorems/a1e4a1c0-6fb1-5afa-a9af-3ec33870bcc9
-- title:
--   Step 2 of Appendix G: E[exp(−2b(s)X_s + C(β^z_s)²)|π^z_s|^ρ] ≤ C₁e^{εz²}
-- statement:
--   Let $\pi$ be a feedback strategy satisfying condition (ii) of Definition 5.1, i.e. the moment bounds (5.4)–(5.5). Fix $(t,x,\beta)\in[0,T)\times\mathbb R^2$, $\varepsilon>0$, $C>0$ and $\rho\ge0$, and write $b(s)=ke^{r(T-s)}$. For a drift $z$, let $X=X^{z,\pi}$ be a solution of the inside wealth equation (5.2) started at $X_t=x$, let $\beta^z$ be the posterior mean (C.1) started at $\beta^z_t=\beta$, and let $\pi^z_s=\pi(s,X_s,\beta^z_s)$.
--
--   **Claim.** There are $\tilde t\in(t,T)$ and $C_1>0$ such that for every $z\in\mathbb R$, every such $X$ and every $s\in[t,\tilde t]$,
--   $$\mathbf E\Big[\exp\big(-2b(s)X_s+C(\beta^z_s)^2\big)\,|\pi^z_s|^{\rho}\Big]\le C_1\,e^{\varepsilon z^2}.$$
--
--   This is the concluding estimate of Step 2 of Appendix G, stated there for $\rho=0,2$. Combined with the growth bounds $|g^z_x|,|g^z_\beta\zeta|\le C_1\exp(-b(s)x+C_2\beta^2+\varepsilon z^2)$ (`step_2_growth_bounds`), it gives the square integrability of the integrands $g^z_x\pi^z\sigma$ and $g^z_\beta\zeta\sigma^{-1}$ of the stochastic integrals in Itô's formula for $g^z(s,X_s,\beta^z_s)$. Those integrals are therefore martingales on $[t,\tilde t]$. The constants $\tilde t$ and $C_1$ do not depend on $z$.
--
--   **Formalization Note** Only condition (ii) of Definition 5.1 is assumed. The estimate is pointwise in $s$, so no measurability of $\pi$ is needed. Expectations are lower Lebesgue integrals and $|\pi^z_s|^\rho$ is a real power.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix G (Proof of Theorem 5.5), Step 2: the estimate sup_{s∈[t,t̃]} E[exp(−2b(s)X_s + Cβ_s²)|π_s|^ρ | X_t=x, β_t=β] ≤ C₁e^{εz²}, ρ = 0, 2, derived by Hölder's inequality from (5.4)–(5.5) and Lemma C.1

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SmoothAmbEq.Gaussian

/-- Appendix G, Step 2 (final claim): if `π` satisfies condition (ii) of Definition 5.1, then for
every `(t, x, β) ∈ [0, T) × ℝ²`, `ε > 0`, `C > 0` and `ρ ≥ 0` (the paper uses `ρ = 0, 2`) there are
`t̃ ∈ (t, T)` and `C₁ > 0` such that for all `z`, every inside wealth `X` started at `(t, x, β)` and
`s ∈ [t, t̃]`, with `b(s) = k e^{r(T-s)}`,
`E[exp(-2b(s)X_s + C(β^z_s)²)|π(s, X_s, β^z_s)|^ρ] ≤ C₁ e^{εz²}`. -/
theorem step_2_moment_bound (M : Model) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (π : Strategy)
    (hπ : AdmissibleII M P W π) {t : ℝ} (ht : t ∈ Ico 0 M.T) (x β ε C ρ : ℝ) (hε : 0 < ε)
    (hC : 0 < C) (hρ : 0 ≤ ρ) :
    ∃ tt ∈ Ioo t M.T, ∃ C₁ > (0 : ℝ), ∀ z : ℝ, ∀ X : ℝ → Ω → ℝ,
      IsInsideWealth M P W π z t x β X → ∀ s ∈ Icc t tt,
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-2 * M.k * Real.exp (M.r * (M.T - s)) * X s ω
            + C * betaZ M W z t β s ω ^ 2) * |π s (X s ω) (betaZ M W z t β s ω)| ^ ρ) ∂P
          ≤ ENNReal.ofReal (C₁ * Real.exp (ε * z ^ 2)) := by
  sorry

end SmoothAmbEq.Gaussian
