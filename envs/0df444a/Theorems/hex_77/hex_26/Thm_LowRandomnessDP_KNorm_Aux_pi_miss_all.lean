-- Prove2me | Theorems.hex_77.hex_26.Thm_LowRandomnessDP_KNorm_Aux_pi_miss_all
-- name    : LowRandomnessDP.KNorm.Aux.pi_miss_all
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:08:56.27551+00:00
-- url     : https://prove2.me/theorems/7726b1d0-e01e-4a7f-affe-fe0e4c33bfa6
-- title:
--   Probability that i.i.d. samples all miss a set
-- statement:
--   Let $\mu$ be a probability measure, $A$ a measurable set with $\mu(A)\ge q\ge0$, and let $\omega_1,\dots,\omega_s$ be independent samples from $\mu$. Then
--   $$
--   \Pr[\omega_i\notin A\text{ for all }i]\ \le\ e^{-sq}.
--   $$
--
--   This is the covering step in the proof of Lemma 3.1: the probability that no random point lands within distance $1-\eta$ of a given anchor point is $(1-\operatorname{vol}((1-\eta)K)/\operatorname{vol}(T))^s\le e^{-s\operatorname{vol}((1-\eta)K)/\operatorname{vol}(T)}$.
-- source:
--   Ghentiyala–Kamath–Kumar–Manurangsi, Overcoming the Randomness-Utility Trade-off in Answering Differentially Private Linear Queries, STOC 2027 submission #514, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/514.pdf, §3.1 proof of Lemma 3.1 (PDF p. 9): Pr[E_q] = (1 - vol((1-η)K)/vol(T))^s ≤ e^{-s·vol((1-η)K)/vol(T)}

import Definitions.hex_d6.hex_84.Def_LowRandomnessDP_KNorm_Sampling

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace LowRandomnessDP.KNorm.Aux

theorem pi_miss_all {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) (hA : MeasurableSet A)
    (s : ℕ) (q : ℝ) (hq : 0 ≤ q) (hμA : ENNReal.ofReal q ≤ μ A) :
    Measure.pi (fun _ : Fin s => μ) {ω | ∀ i, ω i ∉ A} ≤
      ENNReal.ofReal (Real.exp (-(s * q))) := by sorry

end LowRandomnessDP.KNorm.Aux
