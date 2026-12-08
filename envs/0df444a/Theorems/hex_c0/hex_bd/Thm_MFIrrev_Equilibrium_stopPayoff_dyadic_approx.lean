-- Prove2me | Theorems.hex_c0.hex_bd.Thm_MFIrrev_Equilibrium_stopPayoff_dyadic_approx
-- name    : MFIrrev.Equilibrium.stopPayoff_dyadic_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:16:32.471933+00:00
-- url     : https://prove2.me/theorems/c0bdb9fc-fc69-5cb4-87af-da948ea99468
-- title:
--   Dyadic grid stopping times approximate any stopping time in problem (4.13)
-- statement:
--   Work in the setting of Section 2 with $\rho,\delta,c,\kappa>0$, $\phi_j,\zeta_j>0$, Assumption 2.1 and $Q_j>0$, and let
--
--   $$J(x;\tau)=\int_0^{\tau}e^{-(\rho+\delta)t}\big(\eta_{\varepsilon_t}-2c\bar X^x_t\big)dt+\kappa e^{-(\rho+\delta)\tau}$$
--
--   be the payoff of (4.13), with $e^{-(\rho+\delta)\infty}=0$. Let $\tau$ be an $\mathbb F$-stopping time with values in $[0,\infty]$, $x\ge0$, $i$ a regime, and let $M_n\in\mathbb N$ be horizons with $M_n/2^n\to\infty$. Then there are $\mathbb F$-stopping times $\sigma_n$ such that
--
--   1. $\sigma_n$ takes values in the dyadic grid $\{k2^{-n}:0\le k\le M_n\}$;
--   2. the expected payoffs converge:
--
--   $$\lim_{n\to\infty}\mathbb E_{(x,i)}\big[J(x;\sigma_n)\big]=\mathbb E_{(x,i)}\big[J(x;\tau)\big].$$
--
--   In the proof one may take $\sigma_n=\min\{\lceil 2^n\tau\rceil 2^{-n},\,M_n2^{-n}\}$. The statement says that grid stopping rules on finer and longer grids approximate every stopping rule in (4.13), so the value function is the limit of discrete-time values. It is the approximation half of the discrete dynamic programming approach to Proposition 4.2.
--
--   **Formalization Note** Grid points are written $(k:\mathbb R_{\ge0})/2^n$; `Pcond P S i` is $P_{(x,i)}$.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, eq. (4.13)-(4.14), Assumption 2.1, Proposition 4.2 and Appendix A (proof of Proposition 4.2)

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem stopPayoff_dyadic_approx (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hc : 0 < m.c)
    (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (x : ℝ) (hx : 0 ≤ x) (i : Fin 2)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime S.ℱ τ) (M : ℕ → ℕ)
    (hM : Tendsto (fun n => (M n : ℝ) / 2 ^ n) atTop atTop) :
    ∃ σ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime S.ℱ (σ n)) ∧
      (∀ n ω, ∃ k ≤ M n, σ n ω = (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0)) ∧
      Tendsto (fun n => ∫ ω, stopPayoff m S Q x (σ n) ω ∂(Pcond P S i)) atTop
        (𝓝 (∫ ω, stopPayoff m S Q x τ ω ∂(Pcond P S i))) := by sorry
end MFIrrev.Equilibrium
