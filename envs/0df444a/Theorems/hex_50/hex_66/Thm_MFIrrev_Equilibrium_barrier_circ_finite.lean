-- Prove2me | Theorems.hex_50.hex_66.Thm_MFIrrev_Equilibrium_barrier_circ_finite
-- name    : MFIrrev.Equilibrium.barrier_circ_finite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:25:39.184348+00:00
-- url     : https://prove2.me/theorems/50660447-6d13-56eb-9f06-23dc22c5661c
-- title:
--   $E[\int_0^\infty e^{-\rho t}X^\star_t\circ dI^\star_t]<\infty$
-- statement:
--   Work in the setting of Section 2 with $\delta,\rho>0$ and Assumption 2.1, $\rho>2\max\{\sigma_1^2,\sigma_2^2\}$. For barriers $a\in(0,\infty)^2$, an initial state $(x,i)$ with $x>0$, and the barrier control $I^\star$ of (4.11),
--
--   $$I^\star_t=0\vee\sup_{0\le s\le t}\Big(\ln\frac{a_{\varepsilon_s}}{x}+\int_0^s\big(\delta+\tfrac12\sigma^2_{\varepsilon_u}\big)du-\int_0^s\sigma_{\varepsilon_u}dB_u\Big),\qquad t\ge0,$$
--
--   the expected discounted cost of investment is finite:
--
--   $$E_{(x,i)}\Big[\int_{[0,\infty)}e^{-\rho t}X^\star_t\circ dI^\star_t\Big]<\infty ,$$
--
--   where $X^\star_t\circ dI^\star_t=X^\star_tdI^{\star,c}_t+X^\star_{t-}\big(e^{\Delta I^\star_t}-1\big)$ (2.3), including the initial jump at $t=0$.
--
--   Together with the moment bound (A.4) this gives the integrability condition in (2.5) for $I^\star$ (the paper proves it with an Itô–Meyer argument adapted from Shreve–Lehoczky–Gaver (1984), (A.5)–(A.7)).
--
--   **Formalization Note** $\int e^{-\rho t}X\circ dI$ is the platform's `circInt`, the integral of $e^{-\rho t}Y_t$ (with $X=Ye^{I}$) against the Stieltjes measure of $t\mapsto e^{I_t}$.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1, integrability part of 'Admissibility of I*', eqs. (A.5)–(A.7), p. 26

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem barrier_circ_finite (m : Params) (hδ : 0 < m.δ) (hρ : 0 < m.ρ)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j) (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    ∫⁻ ω, circInt m S x (barrier m S a x) m.ρ ω ∂(Pcond P S i) < ⊤ := by sorry
end MFIrrev.Equilibrium
