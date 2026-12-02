-- Prove2me | Theorems.hex_7f.hex_04.Thm_MFIrrev_Equilibrium_barrier_admissible
-- name    : MFIrrev.Equilibrium.barrier_admissible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:17:01.942025+00:00
-- url     : https://prove2.me/theorems/7f049295-8fac-5bcb-afa3-5ea43a77d425
-- title:
--   The barrier control $I^\star$ of (4.11) is admissible
-- statement:
--   Work in the setting of Section 2 and assume $\delta>0$, $\rho>0$ and Assumption 2.1, $\rho>2\max\{\sigma_1^2,\sigma_2^2\}$. Fix barriers $a=(a_1,a_2)\in(0,\infty)^2$, an initial capacity $x>0$ and an initial regime $i$, and let $I^\star$ be the barrier (reflection) control (4.11),
--
--   $$I^\star_t=0\vee\sup_{0\le s\le t}\Big(\ln\frac{a_{\varepsilon_s}}{x}+\int_0^s\big(\delta+\tfrac12\sigma^2_{\varepsilon_u}\big)du-\int_0^s\sigma_{\varepsilon_u}dB_u\Big),$$
--
--   with controlled capacity $X^\star=X^{I^\star}$ of (2.4). Then $I^\star$ is admissible in the sense of (2.5): it is $\mathbb F$-adapted, nonnegative, nondecreasing and right-continuous, and under $P_{(x,i)}$
--
--   1. $\displaystyle\lim_{T\to\infty}E_{(x,i)}\big[e^{-\rho T}|X^\star_T|^2\big]=0$;
--   2. $\displaystyle E_{(x,i)}\Big[\int_0^\infty e^{-\rho t}\big((X^\star_t)^2dt+X^\star_t\circ dI^\star_t\big)\Big]<\infty$.
--
--   This is the first step (admissibility of $I^\star$) of the proof of the verification theorem, Proposition 4.1; it does not involve the candidate value function $w$.
--
--   **Formalization Note** Admissibility is the platform predicate `IsAdmissible`, whose expectations are lower Lebesgue integrals under $P_{(x,i)}$ = `Pcond P S i`; $X\circ dI$ is `circInt`, the integral of $e^{-\rho t}Y_t$ against the Stieltjes measure of $e^{I}$.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1, step 'Admissibility of I*', pp. 25–26, eqs. (A.1)–(A.4) and the integrability bound after (A.4)

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem barrier_admissible (m : Params) (hδ : 0 < m.δ) (hρ : 0 < m.ρ)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j) (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    IsAdmissible m P S x i (barrier m S a x) := by sorry
end MFIrrev.Equilibrium
