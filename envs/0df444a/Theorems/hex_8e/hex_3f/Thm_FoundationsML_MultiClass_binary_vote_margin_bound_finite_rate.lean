-- Prove2me | Theorems.hex_8e.hex_3f.Thm_FoundationsML_MultiClass_binary_vote_margin_bound_finite_rate
-- name    : FoundationsML.MultiClass.binary_vote_margin_bound_finite_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:19:54.330129+00:00
-- url     : https://prove2.me/theorems/8e3fb65e-0029-5745-86be-2c1661fa4889
-- title:
--   Margin bound for voting over a finite base class with $N=\lceil(4/\theta^2)\ln(m/\ln|\mathcal H|)\rceil$ (Schapire et al., Theorem 1)
-- statement:
--   This is Theorem 1 of Schapire, Freund, Bartlett and Lee, *Boosting the margin* (Ann. Statist. 1998, Section 2.1, p. 8): the margin bound for weighted votes over a finite base class, in the explicit form obtained at the end of its proof.
--
--   **Setting.**
--
--   1. $\mathcal D$ is a distribution on $X\times\{-1,+1\}$.
--   2. $\mathcal H=\{h_j:j\in J\}$ is a finite family of measurable base classifiers $h_j:X\to\{-1,+1\}$ with $|\mathcal H|\ge2$.
--   3. $f=\sum_ja_jh_j$ is a weighted average: $a_j\ge0$ and $\sum_ja_j=1$.
--   4. $S$ is an i.i.d. sample of size $m\ge1$, and $\delta>0$.
--
--   **Statement.** There is a measurable event of probability at least $1-\delta$ over $S\sim\mathcal D^m$ on which, for every weighted average $f$ and every $\theta>0$,
--   $$
--   \Pr_{\mathcal D}\big[yf(x)\le0\big]\le\Pr_S\big[yf(x)\le\theta\big]+2\sqrt{\frac{\ln|\mathcal H|}m}+\sqrt{\frac1{2m}\ln\frac{N(N+1)^2|\mathcal H|^N}{\delta}},
--   $$
--   where
--   $$
--   N=\max\Big(1,\Big\lceil\frac4{\theta^2}\ln\frac m{\ln|\mathcal H|}\Big\rceil\Big).
--   $$
--   Since $N=O(\theta^{-2}\log m)$, the deviation terms are $O\big(\frac1{\sqrt m}\big(\frac{\log m\log|\mathcal H|}{\theta^2}+\log\frac1\delta\big)^{1/2}\big)$, which is the form in which the theorem is stated.
--
--   **Formalization Note.** Labels are Boolean, with $\mathrm{true}$ read as $+1$. The maximum with $1$ keeps $N\ge1$ when $m\le\ln|\mathcal H|$, where the ceiling would vanish.
-- source:
--   Schapire, Freund, Bartlett, Lee, Boosting the margin: a new explanation for the effectiveness of voting methods, Ann. Statist. 26(5):1651-1686, 1998, Section 2.1, Theorem 1, final step of the proof (setting N = ceil((4/theta^2) ln(m / ln|H|)) in Eq. (8)), p. 8

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Finset in
theorem binary_vote_margin_bound_finite_rate {X J : Type*} [MeasurableSpace X] [Fintype J] [Nonempty J]
    (hJ : 2 ≤ Fintype.card J)
    (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    (h : J → X → ℝ) (hh : ∀ j x, h j x = 1 ∨ h j x = -1) (hmeas : ∀ j, Measurable (h j))
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) :
    ∃ E : Set (Fin m → X × Bool), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m => D).real E ∧
      ∀ S ∈ E, ∀ a : J → ℝ, (∀ j, 0 ≤ a j) → ∑ j, a j = 1 → ∀ θ : ℝ, 0 < θ →
        D.real {z | (if z.2 then (1 : ℝ) else -1) * ∑ j, a j * h j z.1 ≤ 0} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i =>
            (if (S i).2 then (1 : ℝ) else -1) * ∑ j, a j * h j (S i).1 ≤ θ).card : ℝ) +
          2 * Real.sqrt (Real.log (Fintype.card J) / m) +
          Real.sqrt (Real.log (
            (max 1 ⌈4 / θ ^ 2 * Real.log (m / Real.log (Fintype.card J))⌉₊ : ℕ) *
            ((max 1 ⌈4 / θ ^ 2 * Real.log (m / Real.log (Fintype.card J))⌉₊ : ℕ) + 1) ^ 2 *
            Fintype.card J ^ (max 1 ⌈4 / θ ^ 2 * Real.log (m / Real.log (Fintype.card J))⌉₊) / δ) /
            (2 * m)) := by sorry

end FoundationsML.MultiClass
