-- Prove2me | Theorems.hex_54.hex_f0.Thm_FoundationsML_MultiClass_real_vote_margin_bound_finite_all_theta
-- name    : FoundationsML.MultiClass.real_vote_margin_bound_finite_all_theta
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:41:21.662242+00:00
-- url     : https://prove2.me/theorems/54f0b330-4966-56e2-a685-d2930a3d36c3
-- title:
--   Margin bound for averages of finitely many $[-1,1]$-valued hypotheses, uniform over $\theta\in(0,1]$ (Schapire–Singer Thm 8, finite case)
-- statement:
--   This is the margin bound for voting classifiers built from a finite class of real-valued weak hypotheses, holding simultaneously for all margins $\theta\in(0,1]$. It is the finite-class case of Theorem 8 of Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3), 1999, Appendix B, including the final step (Eqs. (B.6)–(B.7)) that makes the bound uniform in $\theta$.
--
--   **Setting.**
--
--   1. $\mathcal D$ is a probability distribution on $X\times\{-1,+1\}$.
--   2. $\mathcal H=\{h_j:j\in J\}$ is a finite nonempty class of measurable functions $h_j:X\to[-1,1]$.
--   3. A weighted average is $f=\sum_ja_jh_j$ with $a_j\ge0$ and $\sum_ja_j=1$.
--   4. $S\sim\mathcal D^m$ with $m\ge1$, and $\Pr_S$ denotes the empirical frequency.
--
--   **Statement.** Let $N\ge1$ and $\delta>0$. With probability at least $1-\delta$ over $S$ (in the sense of outer measure), for every $\theta\in(0,1]$ and every weighted average $f$,
--   $$
--   \Pr_{\mathcal D}\big[yf(x)\le0\big]\le\Pr_S\big[yf(x)\le\theta\big]+2e^{-N\theta^2/32}+\sqrt{\frac{1}{2m}\ln\frac{4|\mathcal H|^N}{\delta\theta}}.
--   $$
--
--   Up to constants this is the bound of Theorem 8 for a finite class, in which $d\log^2(m/d)$ is replaced by $\log|\mathcal H|$ times a logarithmic factor after optimizing $N$. The deviation term is $\varepsilon(\theta/2,\delta\theta/4)$, where $\varepsilon(\theta,\delta')=2e^{-N\theta^2/8}+\sqrt{\ln(|\mathcal H|^N/\delta')/(2m)}$ is the deviation term of the fixed-margin bound. This is exactly the form produced by the source's dyadic argument.
--
--   **Formalization Note.** Labels are Booleans, with $y=1$ for `true` and $y=-1$ for `false`. The event "for all $\theta$ and all $f$" ranges over uncountably many parameters, and its probability is stated as the measure (outer measure) of the corresponding set of samples. Because the proof only uses countable subadditivity, no measurability assumption is needed.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), Appendix B, Theorem 8 for a finite weak-hypothesis class, with the uniformity-in-theta step Eqs. (B.6)-(B.7), p. 40

import Mathlib

namespace FoundationsML.MultiClass

open Classical MeasureTheory Finset in
theorem real_vote_margin_bound_finite_all_theta {X J : Type*} [MeasurableSpace X] [Fintype J] [Nonempty J]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    (h : J → X → ℝ) (hb : ∀ j x, -1 ≤ h j x ∧ h j x ≤ 1) (hmeas : ∀ j, Measurable (h j))
    (m N : ℕ) (hm : 0 < m) (hN : 0 < N) (δ : ℝ) (hδ : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin m => D).real
      {S | ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ a : J → ℝ, (∀ j, 0 ≤ a j) → ∑ j, a j = 1 →
        D.real {z | (if z.2 then (1 : ℝ) else -1) * ∑ j, a j * h j z.1 ≤ 0} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i =>
            (if (S i).2 then (1 : ℝ) else -1) * ∑ j, a j * h j (S i).1 ≤ θ).card : ℝ) +
          (2 * Real.exp (-(N * (θ / 2) ^ 2 / 8)) +
            Real.sqrt (Real.log (Fintype.card J ^ N / (δ * θ / 4)) / (2 * m)))} := by sorry

end FoundationsML.MultiClass
