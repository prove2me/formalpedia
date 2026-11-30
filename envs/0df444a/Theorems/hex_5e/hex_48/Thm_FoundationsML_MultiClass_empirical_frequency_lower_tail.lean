-- Prove2me | Theorems.hex_5e.hex_48.Thm_FoundationsML_MultiClass_empirical_frequency_lower_tail
-- name    : FoundationsML.MultiClass.empirical_frequency_lower_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:14:36.803531+00:00
-- url     : https://prove2.me/theorems/5e48981a-5b90-519f-bb50-f1ee9ef950dd
-- title:
--   Hoeffding for empirical frequencies: $\mathcal D^m(\mathbf P_S[A]+\varepsilon\le\mathcal D(A))\le e^{-2m\varepsilon^2}$
-- statement:
--   This is Hoeffding's inequality for the empirical frequency of a fixed event under i.i.d. sampling, in the one-sided form used in the proofs of Theorems 1 and 6 of Schapire, Freund, Bartlett and Lee, *Boosting the margin: a new explanation for the effectiveness of voting methods*, Annals of Statistics 26(5):1651–1686, 1998.
--
--   **Setting.** Let $\mathcal D$ be a probability measure on a measurable space $\Omega$, and let $A\subseteq\Omega$ be a measurable event. Draw a sample $S=(z_1,\dots,z_m)\sim\mathcal D^m$ with $m\ge1$, and let
--   $$\mathbf P_S[A]=\frac1m\big|\{i:z_i\in A\}\big|$$
--   be the empirical frequency of $A$.
--
--   **Statement.** For every $\varepsilon\ge0$,
--   $$\mathcal D^m\Big(\big\{S:\ \mathbf P_S[A]+\varepsilon\le\mathcal D(A)\big\}\Big)\le e^{-2m\varepsilon^2}.$$
--
--   So the true probability of an event exceeds its empirical frequency by $\varepsilon$ only with exponentially small probability. A union bound over finitely many events turns this into a uniform deviation bound for a finite family of events, as in Equations (5)–(6) of the source.
--
--   **Formalization Note.** $\mathcal D^m$ is `Measure.pi`, and probabilities are real-valued (`Measure.real`).
-- source:
--   Schapire, Freund, Bartlett, Lee, Boosting the margin: a new explanation for the effectiveness of voting methods, Annals of Statistics 26(5):1651-1686, 1998 (https://doi.org/10.1214/aos/1024691352), proof of Theorem 1 (Chernoff/Hoeffding step behind Equations (5)-(6)), reused in Appendix A, proof of Theorem 6

import Mathlib

namespace FoundationsML.MultiClass

open Classical MeasureTheory ProbabilityTheory Finset in
theorem empirical_frequency_lower_tail {Ω : Type*} [MeasurableSpace Ω] (D : Measure Ω) [IsProbabilityMeasure D]
    (A : Set Ω) (hA : MeasurableSet A) (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin m => D).real
        {S | (1 / (m : ℝ)) * ((univ.filter fun i => S i ∈ A).card : ℝ) + ε ≤ D.real A} ≤
      Real.exp (-2 * m * ε ^ 2) := by sorry

end FoundationsML.MultiClass
