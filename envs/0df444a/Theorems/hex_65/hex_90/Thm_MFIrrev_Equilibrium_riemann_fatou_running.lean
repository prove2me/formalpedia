-- Prove2me | Theorems.hex_65.hex_90.Thm_MFIrrev_Equilibrium_riemann_fatou_running
-- name    : MFIrrev.Equilibrium.riemann_fatou_running
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T14:26:39.091056+00:00
-- url     : https://prove2.me/theorems/659016ed-56fc-5345-956c-ab74f9481d1e
-- title:
--   Fatou for Riemann sums of $e^{-\rho t}c_{\varepsilon_t}X^I_t$
-- statement:
--   Work in the setting of Section 2, let $I$ be a control (an $\mathbb F$-adapted, nonnegative, nondecreasing, right-continuous process) and let $X=X^I$ be the controlled capacity (2.4) started at $x$. Let $c:\{0,1\}\to\mathbb R$ be a regime-dependent coefficient, let $V\ge0$ be a measurable random variable, and let $T>0$. Write $a^+=\max(a,0)$.
--
--   Then the left-endpoint Riemann sums of the discounted running quantity $e^{-\rho t}c_{\varepsilon_t}X_t$ satisfy the Fatou-type inequality
--
--   $$E\Big[V\int_0^T\big(e^{-\rho t}c_{\varepsilon_t}X_t\big)^+\,dt\Big]\;\le\;\liminf_{N\to\infty}E\Big[V\sum_{k=0}^{N-1}\frac TN\big(e^{-\rho t_k}c_{\varepsilon_{t_k}}X_{t_k}\big)^+\Big],\qquad t_k=\frac{kT}{N}.$$
--
--   In the verification theorem (Proposition 4.1), this is how the running profit $\int_0^T e^{-\rho t}\eta_{\varepsilon_t}X_t\,dt$ is recovered from the discrete-time expansion of $e^{-\rho t}w(X_t,\varepsilon_t)$ on a grid, using $\eta_j>0$.
--
--   **Formalization Note** Expectations and time integrals are lower Lebesgue integrals of `ENNReal.ofReal` of the integrands, so the positive part is implicit. The time integral is over $[0,T)$, which has the same Lebesgue measure as $[0,T]$, and the grid points are real numbers converted with `Real.toNNReal`.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1 (verification theorem), pp. 26–27: the running-profit term E∫_0^T e^{-ρt}(η_{ε_t}X^I_t − c(X^I_t)^2)dt in the Itô–Meyer expansion; capacity (2.4), controls p. 6, η of (2.7)

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem riemann_fatou_running (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (x : ℝ) (I : ℝ≥0 → Ω → ℝ) (hI : IsControl S I)
    (c : Fin 2 → ℝ) (V : Ω → ℝ) (hVm : Measurable V) (T : ℝ) (hT : 0 < T) :
    ∫⁻ ω, ENNReal.ofReal (V ω) * (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) *
      c (S.ε t.toNNReal ω) * X m S x I t.toNNReal ω)) ∂P ≤
    liminf (fun N : ℕ => ∫⁻ ω, ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N,
      ENNReal.ofReal (T / N) * ENNReal.ofReal (Real.exp (-m.ρ * (T * k / N)) *
        c (S.ε (T * k / N).toNNReal ω) * X m S x I (T * k / N).toNNReal ω) ∂P) atTop := by sorry
end MFIrrev.Equilibrium
