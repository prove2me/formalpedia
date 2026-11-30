-- Prove2me | Theorems.hex_80.hex_0b.Thm_FoundationsML_MultiClass_multiclass_vote_margin_bound_finite
-- name    : FoundationsML.MultiClass.multiclass_vote_margin_bound_finite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:23:12.273651+00:00
-- url     : https://prove2.me/theorems/800bbe7e-6b1c-50ca-8266-fbc850fa4f24
-- title:
--   Multiclass margin bound for votes over a finite base class (Schapire–Freund–Bartlett–Lee, Theorem 6)
-- statement:
--   This is the multiclass margin bound for voting classifiers over a finite base class: Theorem 6 (finite case) of Schapire, Freund, Bartlett and Lee, *Boosting the margin: a new explanation for the effectiveness of voting methods*, Annals of Statistics 26(5):1651–1686, 1998, Appendix A (*Generalization Error for Multiclass Problems*). The form below is the bound obtained in the proof for a fixed approximation size $N$, before $N$ is optimized.
--
--   **Setting.**
--
--   - $\mathcal D$ is a probability distribution on $X\times Y$, where $Y$ is a finite label set with $k\ge2$ labels.
--   - $\mathcal H$ is a finite set of measurable base classifiers $h:X\times Y\to\{0,1\}$.
--   - The convex hull $\mathcal C$ consists of the functions $f=\sum_ha_hh$ with $a_h\ge0$ and $\sum_ha_h=1$. The margin of $f$ at $(x,y)$ is (Eq. (13))
--   $$\operatorname{margin}(f,x,y)=f(x,y)-\max_{\ell\ne y}f(x,\ell).$$
--   - $S=((x_1,y_1),\dots,(x_m,y_m))\sim\mathcal D^m$ is a sample with $m\ge1$, and $\mathbf P_S$ denotes the empirical frequency on $S$.
--
--   **Statement.** Let $N\ge1$ and $\delta>0$. There is a measurable event $E$ of samples with $\mathcal D^m(E)\ge1-\delta$ such that for every $S\in E$, every $f\in\mathcal C$, and every $\theta>0$,
--   $$\mathbf P_{\mathcal D}\big[\operatorname{margin}(f,x,y)\le0\big]\le\mathbf P_S\big[\operatorname{margin}(f,x,y)\le\theta\big]+k\,e^{-N\theta^2/8}+\sqrt{\frac{\ln\big((N+1)|\mathcal H|^N/\delta\big)}{2m}}.$$
--
--   Since $f$ errs on $(x,y)$ only if $\operatorname{margin}(f,x,y)\le0$, the left side bounds the generalization error of the vote. Choosing $N\approx(4/\theta^2)\ln(mk^2/\ln|\mathcal H|)$ yields the rate
--   $$O\Big(\frac1{\sqrt m}\Big(\frac{\log(mk)\log|\mathcal H|}{\theta^2}+\log\frac1\delta\Big)^{1/2}\Big)$$
--   of Theorem 6. The bound holds simultaneously for all weight vectors and all margins $\theta$, with no measurability assumption on the uncountable family $\mathcal C$, because the good event $E$ is defined through finitely many events.
--
--   **Formalization Note.** $X$ is a measurable space. The label type $L$ is finite with at least two elements and has measurable singletons. Base classifiers are $h_j(x,\ell)\in\{0,1\}$ for $j$ in a finite type $J$, measurable in $x$. The maximum over $\ell\ne y$ is `Finset.sup'` over `univ.erase y`. $\mathcal D^m$ is `Measure.pi`, probabilities are `Measure.real`, and $\mathbf P_S$ is the fraction of indices $i$ satisfying the condition.
-- source:
--   Schapire, Freund, Bartlett, Lee, Boosting the margin: a new explanation for the effectiveness of voting methods, Annals of Statistics 26(5):1651-1686, 1998 (https://doi.org/10.1214/aos/1024691352), Appendix A (Generalization Error for Multiclass Problems), Theorem 6 (finite H) and its proof: the bound P_D[margin<=0] <= P_S[margin<=theta] + k e^{-N theta^2/8} + sqrt(ln(...)/(2m)) for fixed N (preprint pp. 25-27)

import Mathlib

namespace FoundationsML.MultiClass

open Classical MeasureTheory Finset in
theorem multiclass_vote_margin_bound_finite {X L J : Type*} [MeasurableSpace X] [Fintype L] [DecidableEq L] [Nontrivial L]
    [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype J] [Nonempty J]
    (D : Measure (X × L)) [IsProbabilityMeasure D]
    (h : J → X → L → ℝ) (hh : ∀ j x l, h j x l = 0 ∨ h j x l = 1)
    (hmeas : ∀ j l, Measurable fun x => h j x l)
    (m N : ℕ) (hm : 0 < m) (hN : 0 < N) (δ : ℝ) (hδ : 0 < δ) :
    ∃ E : Set (Fin m → X × L), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m => D).real E ∧
      ∀ S ∈ E, ∀ a : J → ℝ, (∀ j, 0 ≤ a j) → ∑ j, a j = 1 → ∀ θ : ℝ, 0 < θ →
        D.real {z | ∑ j, a j * h j z.1 z.2 - (univ.erase z.2).sup' univ_nontrivial.erase_nonempty
            (fun l => ∑ j, a j * h j z.1 l) ≤ 0} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i => ∑ j, a j * h j (S i).1 (S i).2 -
            (univ.erase (S i).2).sup' univ_nontrivial.erase_nonempty
              (fun l => ∑ j, a j * h j (S i).1 l) ≤ θ).card : ℝ) +
          Fintype.card L * Real.exp (-(N * θ ^ 2 / 8)) +
          Real.sqrt (Real.log ((N + 1) * Fintype.card J ^ N / δ) / (2 * m)) := by sorry

end FoundationsML.MultiClass
