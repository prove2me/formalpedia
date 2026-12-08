-- Prove2me | Theorems.hex_9e.hex_78.Thm_MFIrrev_Equilibrium_Xbar_grid_attain
-- name    : MFIrrev.Equilibrium.Xbar_grid_attain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:58:33.816529+00:00
-- url     : https://prove2.me/theorems/9e782553-36ac-51a1-ad52-f9903b042c55
-- title:
--   Optimality of the first hitting of $\kappa$ by the discrete value iteration for problem (4.13)
-- statement:
--   Work in the regime-switching setting of Section 2 with $\rho>0$, $\delta>0$, write $r=\rho+\delta$, and let $P_j=P(\,\cdot\mid\varepsilon_0=j)$. Let $\ell(y,t)=e^{-rt}(\eta_{\varepsilon_t}-2c\bar X^y_t)$ be the discounted running cost of the stopping problem (4.13) and $J(x;\sigma)=\int_0^{\sigma}\ell(x,t)\,dt+\kappa e^{-r\sigma}$ the payoff of a random time $\sigma$.
--
--   Fix the dyadic step $h=2^{-n}$, grid points $s_k=kh$, and a horizon $M$. For a measurable $f:\mathbb R\times\{1,2\}\to\mathbb R$ of linear growth let
--
--   $$(\mathcal P_h f)(y,j)=\mathbb E_{P_j}\Big[\int_0^h\ell(y,t)\,dt+e^{-rh}f\big(\bar X^y_h,\varepsilon_h\big)\Big].$$
--
--   Let $g_0,g_1,\dots$ be measurable on $\mathbb R\times\{1,2\}$ with $|g_k(y,j)|\le K(1+y)$ for $y\ge0$, and assume that wherever $g_{k+1}$ lies strictly below $\kappa$ it satisfies the Bellman equation:
--
--   $$g_{k+1}(y,j)<\kappa\ \Longrightarrow\ g_{k+1}(y,j)=(\mathcal P_h g_k)(y,j)\qquad(y\ge0).$$
--
--   Let $x\ge0$ and let $\sigma$ be an $\mathbb F$-stopping time which, for every $\omega$, equals the first grid time $s_k$, $k\le M$, at which the iterate with the remaining horizon reaches $\kappa$:
--
--   $$\sigma=s_k\quad\text{with}\quad g_{M-k}\big(\bar X^x_{s_k},\varepsilon_{s_k}\big)=\kappa\quad\text{and}\quad g_{M-l}\big(\bar X^x_{s_l},\varepsilon_{s_l}\big)<\kappa\ \text{ for all } l<k.$$
--
--   Then for every regime $i$ the payoff $J(x;\sigma)$ is $P_i$-integrable and
--
--   $$g_M(x,i)=\mathbb E_{P_i}\big[J(x;\sigma)\big].$$
--
--   Together with the discrete verification bound for grid stopping times, this shows that for the value iteration $g_0=\kappa$, $g_{k+1}=\min\{\kappa,\mathcal P_hg_k\}$ the first time the iterate reaches $\kappa$ is an optimal grid stopping rule, and $g_M(x,i)$ is the optimal cost over grid stopping times up to $Mh$. This is the discrete form of the optimality of the hitting time in Proposition 4.2(iii).
--
--   **Formalization Note** `Pcond P S j` is $P_j$ and regime index `0` is the paper's regime 1; `stopPayoff` is $J$; grid points are written $(k:\mathbb R_{\ge0})/2^n$, and the operator $\mathcal P_h$ is spelled out inside the hypothesis.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, eq. (4.13)-(4.14), Proposition 4.2(iii) and Appendix A (proof of Proposition 4.2: 'standard arguments based on strong Markov property')

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem Xbar_grid_attain (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (n M : ℕ) (g : ℕ → ℝ → Fin 2 → ℝ)
    (hg : ∀ k, Measurable fun q : ℝ × Fin 2 => g k q.1 q.2) (K : ℝ)
    (hgb : ∀ k y j, 0 ≤ y → |g k y j| ≤ K * (1 + y))
    (hgk : ∀ k y j, 0 ≤ y → g (k + 1) y j < m.κ → g (k + 1) y j =
      ∫ ω', ((∫ t in (0 : ℝ)..(((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ), runCost m S Q y t ω')
        + Real.exp (-(m.ρ + m.δ) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)) *
          g k (Xbar m S y ((1 : ℝ≥0) / 2 ^ n) ω') (S.ε ((1 : ℝ≥0) / 2 ^ n) ω')) ∂(Pcond P S j))
    (x : ℝ) (hx : 0 ≤ x) (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime S.ℱ σ)
    (hσg : ∀ ω, ∃ k ≤ M, σ ω = (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0) ∧
      g (M - k) (Xbar m S x ((k : ℝ≥0) / 2 ^ n) ω) (S.ε ((k : ℝ≥0) / 2 ^ n) ω) = m.κ ∧
      ∀ l < k, g (M - l) (Xbar m S x ((l : ℝ≥0) / 2 ^ n) ω) (S.ε ((l : ℝ≥0) / 2 ^ n) ω) < m.κ)
    (i : Fin 2) :
    Integrable (stopPayoff m S Q x σ) (Pcond P S i) ∧
      g M x i = ∫ ω, stopPayoff m S Q x σ ω ∂(Pcond P S i) := by sorry
end MFIrrev.Equilibrium
