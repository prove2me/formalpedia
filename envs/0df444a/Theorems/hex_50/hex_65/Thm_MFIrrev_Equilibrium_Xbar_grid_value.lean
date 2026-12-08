-- Prove2me | Theorems.hex_50.hex_65.Thm_MFIrrev_Equilibrium_Xbar_grid_value
-- name    : MFIrrev.Equilibrium.Xbar_grid_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:12:00.741527+00:00
-- url     : https://prove2.me/theorems/506579c4-2491-5af1-b589-afc93d4727bb
-- title:
--   The discrete value iteration is attained by a grid stopping time and dominates the value of (4.13)
-- statement:
--   Work in the setting of Section 2 with $\rho,\delta,c,\kappa>0$, $\phi_j,\zeta_j>0$, Assumption 2.1 and $Q_j>0$. Let $r=\rho+\delta$, $h=2^{-n}$, $s_k=kh$, let $J(x;\sigma)$ be the payoff of (4.13) and $v$ its value function, and let
--
--   $$(\mathcal P_h f)(y,j)=\mathbb E_{P_j}\Big[\int_0^he^{-rt}\big(\eta_{\varepsilon_t}-2c\bar X^y_t\big)dt+e^{-rh}f\big(\bar X^y_h,\varepsilon_h\big)\Big].$$
--
--   Let $g_0,g_1,\dots$ be the value iteration $g_0\equiv\kappa$, $g_{k+1}=\min\{\kappa,\mathcal P_hg_k\}$, assumed measurable with a common linear growth bound $|g_k(y,j)|\le K(1+y)$ on $y\ge0$. Fix $M\in\mathbb N$, $x\ge0$ and a regime $i$. Then there is an $\mathbb F$-stopping time $\sigma$ such that:
--
--   1. $\sigma$ is the first grid time at which the iterate with the remaining horizon reaches $\kappa$: for each $\omega$, $\sigma=s_k$ for some $k\le M$ with $g_{M-k}(\bar X^x_{s_k},\varepsilon_{s_k})=\kappa$ and $g_{M-l}(\bar X^x_{s_l},\varepsilon_{s_l})<\kappa$ for all $l<k$;
--   2. $J(x;\sigma)$ is $P_i$-integrable and $g_M(x,i)=\mathbb E_{P_i}[J(x;\sigma)]$;
--   3. consequently
--
--   $$v(x,i)\le g_M(x,i).$$
--
--   Thus the discrete value iteration bounds the value function (4.13) from above and is attained by an explicit grid stopping rule. This is one half of the approximation of $v$ by discrete dynamic programming, used to prove that the hitting time of Proposition 4.2(iii) is optimal.
--
--   **Formalization Note** Grid points are written $(k:\mathbb R_{\ge0})/2^n$, `Pcond P S j` is $P_j$, regime index `0` is the paper's regime 1, and the operator $\mathcal P_h$ is spelled out inside the recursion hypothesis.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, eq. (4.13)-(4.14), Proposition 4.2(iii) and Appendix A (proof of Proposition 4.2)

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem Xbar_grid_value (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω)
    (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hc : 0 < m.c)
    (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (n M : ℕ) (g : ℕ → ℝ → Fin 2 → ℝ)
    (hg : ∀ k, Measurable fun q : ℝ × Fin 2 => g k q.1 q.2) (K : ℝ)
    (hgb : ∀ k y j, 0 ≤ y → |g k y j| ≤ K * (1 + y)) (hg0 : ∀ y j, g 0 y j = m.κ)
    (hgk : ∀ k y j, g (k + 1) y j = min m.κ
        (∫ ω', ((∫ t in (0 : ℝ)..(((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ), runCost m S Q y t ω')
          + Real.exp (-(m.ρ + m.δ) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)) *
            g k (Xbar m S y ((1 : ℝ≥0) / 2 ^ n) ω') (S.ε ((1 : ℝ≥0) / 2 ^ n) ω'))
          ∂(Pcond P S j)))
    (x : ℝ) (hx : 0 ≤ x) (i : Fin 2) :
    ∃ σ : Ω → WithTop ℝ≥0, IsStoppingTime S.ℱ σ ∧
      (∀ ω, ∃ k ≤ M, σ ω = (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0) ∧
        g (M - k) (Xbar m S x ((k : ℝ≥0) / 2 ^ n) ω) (S.ε ((k : ℝ≥0) / 2 ^ n) ω) = m.κ ∧
        ∀ l < k, g (M - l) (Xbar m S x ((l : ℝ≥0) / 2 ^ n) ω) (S.ε ((l : ℝ≥0) / 2 ^ n) ω) < m.κ) ∧
      Integrable (stopPayoff m S Q x σ) (Pcond P S i) ∧
      g M x i = ∫ ω, stopPayoff m S Q x σ ω ∂(Pcond P S i) ∧
      vStop m P S Q x i ≤ g M x i := by sorry
end MFIrrev.Equilibrium
