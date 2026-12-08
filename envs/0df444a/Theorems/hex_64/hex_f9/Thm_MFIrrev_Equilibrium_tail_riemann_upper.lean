-- Prove2me | Theorems.hex_64.hex_f9.Thm_MFIrrev_Equilibrium_tail_riemann_upper
-- name    : MFIrrev.Equilibrium.tail_riemann_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T14:53:58.65647+00:00
-- url     : https://prove2.me/theorems/64f99c0b-a35b-5dc0-b97a-2563a6b5309a
-- title:
--   Tail Riemann bound for $E[X_t^2\mathbf 1_{\{X_t>n\}}]$
-- statement:
--   Work in the setting of Section 2 with $\delta\ge0$ and $\rho\ge0$. Let $I$ be a control and let $X=X^I$ be the controlled capacity (2.4) started at $x\ge0$. Let $V\ge0$ be an $\mathcal F_0$-measurable random variable with $E[VX_s^2]<\infty$ for every $s\ge0$. Let $n>0$, $T>0$ and $N\ge1$, put $h=T/N$ and $t_k=kh$, and assume $e^{2\delta h}\le2$.
--
--   Then the Riemann sums of the second moment of $X$ restricted to the event $\{X>n\}$ are dominated by the time integral of the second moment restricted to $\{X>n/2\}$:
--
--   $$E\Big[V\sum_{k=0}^{N-1}h\,e^{-\rho t_k}X_{t_k}^2\mathbf 1_{\{X_{t_k}>n\}}\Big]\;\le\;4e^{\rho h}\,E\Big[V\int_0^Te^{-\rho t}X_t^2\mathbf 1_{\{X_t>n/2\}}\,dt\Big].$$
--
--   In the verification theorem (Proposition 4.1), this is the uniform-integrability estimate that makes the error terms of the discrete-time expansion of $e^{-\rho t}w(X_t,\varepsilon_t)$ on the event $\{X>n\}$ small as $n\to\infty$, uniformly in the mesh $h$. The right-hand side tends to $0$ as $n\to\infty$ whenever $E[V\int_0^Te^{-\rho t}X_t^2dt]<\infty$, which the admissibility condition (2.5) guarantees.
--
--   **Formalization Note** Expectations and the time integral are lower Lebesgue integrals of `ENNReal.ofReal` of the integrands. The time integral is over $[0,T)$, and the grid points are real numbers converted with `Real.toNNReal`.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1 (verification theorem), pp. 26–27: passage to the limit in the Itô–Meyer expansion of e^{-ρt}w(X^I_t, ε_t) using E∫_0^∞ e^{-ρt}(X^I_t)^2 dt < ∞ from (2.5); capacity (2.4)

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem tail_riemann_upper (m : Params) (hδ : 0 ≤ m.δ) (hρ : 0 ≤ m.ρ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (x : ℝ) (hx : 0 ≤ x) (I : ℝ≥0 → Ω → ℝ) (hI : IsControl S I) (V : Ω → ℝ) (hVm : Measurable[S.ℱ 0] V)
    (hV0 : ∀ ω, 0 ≤ V ω) (hfin : ∀ s : ℝ≥0, ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I s ω ^ 2) ∂P ≠ ⊤)
    (n : ℝ) (hn : 0 < n) (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N)
    (h2 : Real.exp (2 * m.δ * (T / N)) ≤ 2) :
    ∫⁻ ω, ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N,
      ENNReal.ofReal (T / N) * ENNReal.ofReal (Real.exp (-m.ρ * (T * k / N)) *
        (if n < X m S x I (T * k / N).toNNReal ω then X m S x I (T * k / N).toNNReal ω ^ 2 else 0)) ∂P ≤
    ENNReal.ofReal (4 * Real.exp (m.ρ * (T / N))) *
      ∫⁻ ω, ENNReal.ofReal (V ω) * (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) *
        (if n / 2 < X m S x I t.toNNReal ω then X m S x I t.toNNReal ω ^ 2 else 0))) ∂P := by sorry
end MFIrrev.Equilibrium
