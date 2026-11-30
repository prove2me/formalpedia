-- Prove2me | Theorems.hex_b2.hex_5d.Thm_FoundationsML_MultiClass_real_vote_margin_bound_finite_fixed_theta
-- name    : FoundationsML.MultiClass.real_vote_margin_bound_finite_fixed_theta
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:38:44.406242+00:00
-- url     : https://prove2.me/theorems/b25dafa5-044d-5398-8d45-0cf3beeddc44
-- title:
--   Margin bound for averages of finitely many $[-1,1]$-valued hypotheses, fixed $\theta$ (Schapire–Singer Thm 8, finite case)
-- statement:
--   This is the margin bound for voting classifiers built from a finite class of real-valued weak hypotheses, at a fixed margin $\theta$. It is the finite-class case of Theorem 8 in Appendix B of Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3), 1999, proved by the method of Schapire, Freund, Bartlett and Lee (*Boosting the margin*, Annals of Statistics 26(5), 1998, proof of Theorem 1, finite case). Schapire and Singer extend this method to real-valued predictions.
--
--   **Setting.**
--
--   1. $\mathcal D$ is a probability distribution on $X\times\{-1,+1\}$.
--   2. $\mathcal H=\{h_j:j\in J\}$ is a finite nonempty class of measurable functions $h_j:X\to[-1,1]$.
--   3. A weighted average is $f=\sum_ja_jh_j$ with $a_j\ge0$ and $\sum_ja_j=1$, so that $yf(x)\in[-1,1]$ is the margin of $(x,y)$.
--   4. $S=((x_1,y_1),\dots,(x_m,y_m))\sim\mathcal D^m$ with $m\ge1$, and $\Pr_S$ is the empirical frequency.
--
--   **Statement.** Let $N\ge1$, $\theta>0$ and $\delta>0$. There is a measurable event $E$ with $\mathcal D^m(E)\ge1-\delta$ such that, for every $S\in E$ and every weighted average $f$,
--   $$
--   \Pr_{\mathcal D}\big[yf(x)\le0\big]\le\Pr_S\big[yf(x)\le\theta\big]+2e^{-N\theta^2/8}+\sqrt{\frac{\ln\big(|\mathcal H|^N/\delta\big)}{2m}}.
--   $$
--
--   The bound holds simultaneously for all (uncountably many) weight vectors, with no measurability assumption on the convex hull. The reason is that the good event $E$ is defined through the finitely many unweighted averages of $N$ elements of $\mathcal H$. Choosing $N\approx(8/\theta^2)\ln(m/\ln|\mathcal H|)$ gives the familiar rate $O\big(\sqrt{\log m\log|\mathcal H|/(m\theta^2)}+\sqrt{\log(1/\delta)/m}\big)$. Uniformity over $\theta$ follows by the dyadic union bound of Eqs. (B.6)–(B.7).
--
--   **Formalization Note.** Labels are Booleans, with $y=1$ for `true` and $y=-1$ for `false`. $\mathcal D^m$ is `Measure.pi`, probabilities are `Measure.real`, and $\Pr_S$ is the fraction of indices satisfying the condition.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), Section 5 p. 12 and Appendix B, Theorem 8 (finite weak-hypothesis class, fixed theta), via the method of Schapire, Freund, Bartlett, Lee, Boosting the margin, Ann. Statist. 26(5), 1998, proof of Theorem 1 (finite case)

import Mathlib

namespace FoundationsML.MultiClass

open Classical MeasureTheory Finset in
theorem real_vote_margin_bound_finite_fixed_theta {X J : Type*} [MeasurableSpace X] [Fintype J] [Nonempty J]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    (h : J → X → ℝ) (hb : ∀ j x, -1 ≤ h j x ∧ h j x ≤ 1) (hmeas : ∀ j, Measurable (h j))
    (m N : ℕ) (hm : 0 < m) (hN : 0 < N) (θ : ℝ) (hθ : 0 < θ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ E : Set (Fin m → X × Bool), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m => D).real E ∧
      ∀ S ∈ E, ∀ a : J → ℝ, (∀ j, 0 ≤ a j) → ∑ j, a j = 1 →
        D.real {z | (if z.2 then (1 : ℝ) else -1) * ∑ j, a j * h j z.1 ≤ 0} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i =>
            (if (S i).2 then (1 : ℝ) else -1) * ∑ j, a j * h j (S i).1 ≤ θ).card : ℝ) +
          2 * Real.exp (-(N * θ ^ 2 / 8)) +
          Real.sqrt (Real.log (Fintype.card J ^ N / δ) / (2 * m)) := by sorry

end FoundationsML.MultiClass
