-- Prove2me | Theorems.hex_7d.hex_8c.Thm_MFIrrev_Equilibrium_barrier_second_moment
-- name    : MFIrrev.Equilibrium.barrier_second_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:25:39.045996+00:00
-- url     : https://prove2.me/theorems/7d8c5f87-ef5e-5222-bf6d-8a911ac898a9
-- title:
--   Moment bound (A.4): $E[|X^\star_T|^2]\le Ce^{2\bar\sigma^2T}$
-- statement:
--   Work in the setting of Section 2 with $\delta>0$, and let $\bar\sigma^2=\max\{\sigma_1^2,\sigma_2^2\}$. For barriers $a\in(0,\infty)^2$, an initial state $(x,i)$ with $x>0$, and the barrier control $I^\star$ of (4.11),
--
--   $$I^\star_t=0\vee\sup_{0\le s\le t}\Big(\ln\frac{a_{\varepsilon_s}}{x}+\int_0^s\big(\delta+\tfrac12\sigma^2_{\varepsilon_u}\big)du-\int_0^s\sigma_{\varepsilon_u}dB_u\Big),\qquad t\ge0,$$
--
--   the controlled capacity $X^\star=X^{I^\star}$ of (2.4) has an exponentially controlled second moment: there is a constant $C=C(x,a)$ such that
--
--   $$E_{(x,i)}\big[|X^\star_T|^2\big]\le C\,e^{2\bar\sigma^2T}\qquad\text{for all }T\ge0 .$$
--
--   This is the moment estimate (A.4) of the paper (there written $E_{(x,i)}[|X^\star_T|^2]\le\hat C(x)\sigma^2Te^{2\sigma^2T}$ and obtained via Girsanov's theorem and the Burkholder–Davis–Gundy inequality). Under Assumption 2.1, $\rho>2\bar\sigma^2$, it yields $\lim_{T\to\infty}E_{(x,i)}[e^{-\rho T}|X^\star_T|^2]=0$.
--
--   **Formalization Note** The expectation is a lower Lebesgue integral under $P_{(x,i)}$ = `Pcond P S i`; the constant is allowed to depend on $x$ and $a$ but not on $T$.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1, eqs. (A.1)–(A.4), pp. 25–26

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem barrier_second_moment (m : Params) (hδ : 0 < m.δ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j) (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    ∃ C : ℝ, ∀ T : ℝ≥0,
      ∫⁻ ω, ENNReal.ofReal (X m S x (barrier m S a x) T ω ^ 2) ∂(Pcond P S i) ≤
        ENNReal.ofReal (C * Real.exp (2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) * T)) := by sorry
end MFIrrev.Equilibrium
