-- Prove2me | Theorems.hex_4e.hex_10.Thm_FoundationsML_MultiClass_margin_cost_family_convex_hull_bound
-- name    : FoundationsML.MultiClass.margin_cost_family_convex_hull_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:17:22.56861+00:00
-- url     : https://prove2.me/theorems/4e10a235-e789-5b7e-911d-37225fe909da
-- title:
--   Margin cost functions on $\mathrm{conv}(\mathcal H)$: w.p. $\ge1-\alpha$, $P\{\tilde f\le0\}\le\inf_N[P_n\varphi_N(\tilde f)+4L_NR_n(\mathcal H)+\sqrt{\log N/n}]+t_\alpha/\sqrt n$
-- statement:
--   This is the margin-cost-function bound for convex combinations of classifiers on p. 28 of Koltchinskii and Panchenko. Theorem 1 is applied over the closed convex hull of a base class, with an arbitrary sequence of Lipschitz cost functions, and the complexity term is the Rademacher average of the base class. Bounds of this form were used by Mason, Bartlett and Baxter for boosting algorithms that minimize margin cost functionals.
--
--   Let $\mathcal H=\{h_j:j\in\iota\}$ be a countable, uniformly bounded family of measurable functions $S\to\mathbb R$, and let $\mathrm{conv}(\mathcal H)$ be its closed convex hull: the pointwise limits of convex combinations of members of $\mathcal H$. Labelled examples $Z_i=(X_i,Y_i)\in S\times\{-1,1\}$ are i.i.d. with law $P$, $P_n$ is their empirical measure, $\tilde f(x,y)=yf(x)$, and
--   $$
--   R_n(\mathcal H)=\mathbb E\sup_{h\in\mathcal H}\Big|\frac1n\sum_{i=1}^n\varepsilon_ih(X_i)\Big| .
--   $$
--   Let $\varphi_1,\varphi_2,\dots$ be cost functions with $\varphi_N\ge I_{(-\infty,0]}$, $\varphi_N$ Lipschitz with constant $L_N$. Then for every $\alpha\in(0,1)$ and $n\ge1$, with probability at least $1-\alpha$, every $f\in\mathrm{conv}(\mathcal H)$ satisfies
--   $$
--   P\{\tilde f\le0\}\le\inf_{N\ge1}\Big[P_n\varphi_N(\tilde f)+4L_NR_n(\mathcal H)+\Big(\frac{\log N}{n}\Big)^{1/2}\Big]+\sqrt{\frac1{2n}\log\frac2\alpha} .
--   $$
--
--   When $\mathcal H$ is a VC class of dimension $V(\mathcal H)$, $R_n(\mathcal H)\le C\sqrt{V(\mathcal H)/n}$, and this is the bound displayed in the paper. The cost functions are not required to be bounded or monotone.
--
--   **Formalization Note** The cost functions are indexed by $k=N-1\in\mathbb N$, so $\log N$ appears as $\log(k+1)$. Labels are encoded as `Bool`, with $y=1$ for `true`. The probability is the outer probability.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 5, last paragraph (margin cost functions bound from Theorem 1 on conv(H)), p. 28 (arXiv version); stated with R_n(H) in place of C sqrt(V(H)/n)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset Filter Topology

theorem margin_cost_family_convex_hull_bound {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure (S × Bool)) [IsProbabilityMeasure P] (H : ι → S → ℝ)
    (hHm : ∀ j, Measurable (H j)) (hHb : ∃ B : ℝ, ∀ j x, |H j x| ≤ B)
    (φ : ℕ → ℝ → ℝ) (L : ℕ → ℝ) (hL : ∀ k, 0 ≤ L k)
    (hlip : ∀ k x y, |φ k x - φ k y| ≤ L k * |x - y|)
    (hind : ∀ k x, Set.indicator (Set.Iic (0 : ℝ)) 1 x ≤ φ k x)
    (n : ℕ) (hn : 0 < n) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    let Rn : ℝ := ∫ Z, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * H j (Z i).1|
        ∂(Measure.pi fun _ : Fin n => P)
    let C : Set (S → ℝ) := {f | ∃ fN : ℕ → S → ℝ,
        (∀ x, Tendsto (fun N => fN N x) atTop (𝓝 (f x))) ∧
        ∀ N, ∃ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ),
          (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, h j ∈ Set.range H) ∧ fN N = ∑ j, w j • h j}
    (Measure.pi fun _ : Fin n => P)
      {Z : Fin n → S × Bool | ∃ f ∈ C,
        (P {z | (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0}).toReal >
        (⨅ k : ℕ, ((1 / (n : ℝ)) * ∑ i, φ k ((if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1) +
          4 * L k * Rn + Real.sqrt (Real.log (k + 1) / n))) +
        Real.sqrt (1 / 2 * Real.log (2 / α)) / Real.sqrt n} ≤
      ENNReal.ofReal α := by sorry

end FoundationsML.MultiClass
