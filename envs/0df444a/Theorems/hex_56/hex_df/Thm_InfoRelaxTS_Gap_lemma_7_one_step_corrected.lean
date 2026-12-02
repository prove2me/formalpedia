-- Prove2me | Theorems.hex_56.hex_df.Thm_InfoRelaxTS_Gap_lemma_7_one_step_corrected
-- name    : InfoRelaxTS.Gap.lemma_7_one_step_corrected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:27:24.838823+00:00
-- url     : https://prove2.me/theorems/56df67fc-e4f6-5e6c-83a3-63e3a20af714
-- title:
--   Lemma 7 (one-step form, union over arms explicit)
-- statement:
--   This is the one-step core of Lemma 7 of Min, Maglaras and Moallemi (the confidence-interval argument behind Theorem 3), with the union over arms written explicitly.
--
--   Let $(\Omega,\mathcal F,\mathbb P)$ be a probability space and $K$ a number of arms. Let $A^*:\Omega\to\{1,\dots,K\}$ be a measurable random arm (in the application, the arm chosen by the inner problem with full knowledge of $\omega$), and write $p_b=\mathbb P(A^*=b)$. By probability matching (Proposition 7), $p_b$ is also the probability that the IRS policy plays $b$, independently of $\omega$. Let $\mu^U_a,\mu^L_a$ be integrable random variables (the upper and lower ends in (237)) and $U_a,L_a$ deterministic confidence bounds. Then
--
--   $$
--   \mathbb E\big[\mu^U_{A^*}\big]-\sum_b p_b\,\mathbb E\big[\mu^L_b\big]
--   \le\sum_{a=1}^K\mathbb E\big[(\mu^U_a-U_a)^+\big]+\sum_b p_b\,\mathbb E\big[(L_b-\mu^L_b)^+\big]+\sum_a p_a\,(U_a-L_a).
--   $$
--
--   The left-hand side bounds the expected one-period suboptimality $\mathbb E[Q(a^*)]-\mathbb E[Q(A^\pi)]$ through (237). Summed over periods, this gives Lemma 7's bound (240) with $C^U$ replaced by $\sum_a C^U(a)$. Because $A^*$ depends on $\omega$, the overshoot term $\mathbb E[(\mu^U_{A^*}-U_{A^*})^+]$ can only be bounded by the sum over all arms of the per-arm bounds (238), not by a single arm's bound as in (240). This is the factor $K$ in the upper-error term.
--
--   **Formalization Note** $p_b$ is written as `(P (Astar ⁻¹' {b})).toReal`.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Appendix D.4.4, Lemma 7, eqs. (237)-(240) and its proof (241)-(244)

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem lemma_7_one_step_corrected {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {K : ℕ} (Astar : Ω → Fin K) (hA : Measurable Astar)
    (μU μL : Fin K → Ω → ℝ) (hU : ∀ a, Integrable (μU a) P) (hL : ∀ a, Integrable (μL a) P)
    (U L : Fin K → ℝ) :
    ∫ ω, μU (Astar ω) ω ∂P - ∑ b, (P (Astar ⁻¹' {b})).toReal * ∫ ω, μL b ω ∂P ≤
      ∑ a, ∫ ω, max (μU a ω - U a) 0 ∂P +
      ∑ b, (P (Astar ⁻¹' {b})).toReal * ∫ ω, max (L b - μL b ω) 0 ∂P +
      ∑ a, (P (Astar ⁻¹' {a})).toReal * (U a - L a) := by sorry

end InfoRelaxTS.Gap
