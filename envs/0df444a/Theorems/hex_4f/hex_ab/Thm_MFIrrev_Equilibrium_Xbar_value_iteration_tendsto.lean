-- Prove2me | Theorems.hex_4f.hex_ab.Thm_MFIrrev_Equilibrium_Xbar_value_iteration_tendsto
-- name    : MFIrrev.Equilibrium.Xbar_value_iteration_tendsto
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:18:16.33551+00:00
-- url     : https://prove2.me/theorems/4fab97ad-0d3e-5928-9a69-598152dc2321
-- title:
--   Discrete value iteration converges to the value function of (4.13)
-- statement:
--   Work in the setting of Section 2 with $\rho,\delta,c,\kappa>0$, $\phi_j,\zeta_j>0$, Assumption 2.1 and $Q_j>0$; let $v$ be the value function (4.13) and $r=\rho+\delta$. For each $n$ let $h_n=2^{-n}$ and
--
--   $$(\mathcal P_{h}f)(y,j)=\mathbb E_{P_j}\Big[\int_0^{h}e^{-rt}\big(\eta_{\varepsilon_t}-2c\bar X^y_t\big)dt+e^{-rh}f\big(\bar X^y_{h},\varepsilon_{h}\big)\Big],$$
--
--   and let $g^{(n)}_k$ be the value iteration on the grid of mesh $h_n$:
--
--   $$g^{(n)}_0\equiv\kappa,\qquad g^{(n)}_{k+1}=\min\big\{\kappa,\ \mathcal P_{h_n}g^{(n)}_k\big\},$$
--
--   assumed measurable with linear growth bounds $|g^{(n)}_k(y,j)|\le K_n(1+y)$ on $y\ge0$ (uniform in $k$ for each fixed $n$). If the horizons $M_n$ satisfy $M_n2^{-n}\to\infty$, then for every $x\ge0$ and every regime $i$
--
--   $$\lim_{n\to\infty}g^{(n)}_{M_n}(x,i)=v(x,i).$$
--
--   So the value function of the continuous-time stopping problem (4.13) is the limit of discrete dynamic programming values on dyadic grids whose mesh tends to zero and whose horizon tends to infinity. Combined with the threshold structure of the discrete problems, this is used to identify the optimal stopping time of Proposition 4.2(iii).
--
--   **Formalization Note** The step is written $(1:\mathbb R_{\ge0})/2^n$, `Pcond P S j` is $P_j$, regime index `0` is the paper's regime 1, and $\mathcal P_h$ is spelled out inside the recursion hypothesis.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, eq. (4.13)-(4.14), Assumption 2.1, Proposition 4.2 and Appendix A (proof of Proposition 4.2)

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem Xbar_value_iteration_tendsto (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω)
    (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hc : 0 < m.c)
    (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (g : ℕ → ℕ → ℝ → Fin 2 → ℝ) (K : ℕ → ℝ)
    (hg : ∀ n k, Measurable fun q : ℝ × Fin 2 => g n k q.1 q.2)
    (hgb : ∀ n k y j, 0 ≤ y → |g n k y j| ≤ K n * (1 + y)) (hg0 : ∀ n y j, g n 0 y j = m.κ)
    (hgk : ∀ n k y j, g n (k + 1) y j = min m.κ
        (∫ ω', ((∫ t in (0 : ℝ)..(((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ), runCost m S Q y t ω')
          + Real.exp (-(m.ρ + m.δ) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)) *
            g n k (Xbar m S y ((1 : ℝ≥0) / 2 ^ n) ω') (S.ε ((1 : ℝ≥0) / 2 ^ n) ω'))
          ∂(Pcond P S j)))
    (M : ℕ → ℕ) (hM : Tendsto (fun n => (M n : ℝ) / 2 ^ n) atTop atTop)
    (x : ℝ) (hx : 0 ≤ x) (i : Fin 2) :
    Tendsto (fun n => g n (M n) x i) atTop (𝓝 (vStop m P S Q x i)) := by sorry
end MFIrrev.Equilibrium
