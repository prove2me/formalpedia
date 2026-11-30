-- Prove2me | Theorems.hex_6d.hex_0b.Thm_FoundationsML_ModelSelection_zero_empirical_error_probability
-- name    : FoundationsML.ModelSelection.zero_empirical_error_probability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:56:57.926968+00:00
-- url     : https://prove2.me/theorems/6d0be47a-25fd-41b0-ba43-8fd9b52f33bb
-- title:
--   Zero empirical error probability: $\mathbb P[\widehat R_S(h)=0]=(1-R(h))^m\le e^{-mR(h)}$
-- statement:
--   The probability that a fixed hypothesis is consistent with an i.i.d. sample is exactly $(1-R(h))^m$.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target and $h$ a hypothesis whose disagreement set $\{x:h(x)\ne c(x)\}$ is measurable. For every sample size $m\ge0$,
--   $$\mathop{\mathbb P}_{S\sim D^m}\big[\widehat R_S(h)=0\big]=\big(1-R(h)\big)^m\le e^{-mR(h)}.$$
--
--   The remark after (4.6) on p. 67 notes that the empirical error of the ERM solution for $H_{k_0}$ is zero, which holds in particular if $H_{k_0}$ contains the Bayes classifier, and that SRM then only needs to inspect finitely many indices. In the deterministic-label setting of the chapter, the Bayes classifier has error $0$. The identity shows that such a hypothesis has zero empirical error with probability $(1-0)^m=1$, so the remark applies almost surely. Conversely, a hypothesis with error $R(h)\ge\varepsilon$ is consistent with the sample with probability at most $e^{-m\varepsilon}$, the basic estimate behind learning bounds in the consistent case.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, remark after Eq. (4.6), p. 67; cf. the proof of Theorem 2.5, p. 21

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Probability that a fixed hypothesis has zero empirical error (Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, remark after (4.6), p. 67):
`P_{S∼D^m}[R̂_S(h) = 0] = (1 − R(h))^m ≤ exp(−m R(h))`. In particular, if `R(h) = 0` the
empirical error of `h` vanishes almost surely. -/
theorem zero_empirical_error_probability {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) :
    (Measure.pi (fun _ : Fin m => D) {S | EmpiricalError S c h = 0}).toReal =
        (1 - GeneralizationError D c h) ^ m ∧
      (Measure.pi (fun _ : Fin m => D) {S | EmpiricalError S c h = 0}).toReal ≤
        Real.exp (-(m * GeneralizationError D c h)) := by sorry

end FoundationsML.ModelSelection
