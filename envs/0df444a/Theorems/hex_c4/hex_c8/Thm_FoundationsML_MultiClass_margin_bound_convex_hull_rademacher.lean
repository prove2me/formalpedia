-- Prove2me | Theorems.hex_c4.hex_c8.Thm_FoundationsML_MultiClass_margin_bound_convex_hull_rademacher
-- name    : FoundationsML.MultiClass.margin_bound_convex_hull_rademacher
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:05:00.891137+00:00
-- url     : https://prove2.me/theorems/c4c88cf1-11b9-514e-a7b8-4e14c4085238
-- title:
--   Margin bound on the convex hull: $P\{\tilde f\le0\}\le\inf_\delta[P_n\varphi(\tilde f/\delta)+\frac{8L}{\delta}R_n(\mathcal H)+\cdots]+t/\sqrt n$ (KP Thm 12)
-- statement:
--   This is Theorem 12 of Koltchinskii and Panchenko: the margin bound for the closed convex hull of a base class, with the complexity term given by the Rademacher average of the base class alone. It is the basic generalization bound for boosting and other methods of combining classifiers.
--
--   Let $(S,\mathcal A)$ be a measurable space and $\mathcal H=\{h_j: j\in\iota\}$ a countable, uniformly bounded family of measurable functions $S\to\mathbb R$. The labels are $\pm1$, so a labelled example is $z=(x,y)\in S\times\{-1,1\}$, drawn from a probability distribution $P$. For $f:S\to\mathbb R$ put $\tilde f(x,y)=yf(x)$. Let $Z_1,\dots,Z_n$ be i.i.d. with law $P$, $Z_i=(X_i,Y_i)$, and let $P_n$ be their empirical measure. The Rademacher average of the base class is
--   $$
--   R_n(\mathcal H)=\mathbb E\,\sup_{h\in\mathcal H}\Big|\frac1n\sum_{i=1}^n\varepsilon_i h(X_i)\Big| ,
--   $$
--   where $\varepsilon_1,\dots,\varepsilon_n$ are independent Rademacher signs. The closed convex hull $\mathrm{conv}(\mathcal H)$ consists of all $f:S\to\mathbb R$ that are pointwise limits $f(x)=\lim_N f_N(x)$ of convex combinations $f_N=\sum_{j=1}^{m_N}w^N_jh^N_j$ with $w^N_j\ge0$, $\sum_jw^N_j=1$ and $h^N_j\in\mathcal H$.
--
--   Let $\varphi:\mathbb R\to\mathbb R$ be non-increasing, $L$-Lipschitz, and satisfy $\varphi\ge I_{(-\infty,0]}$. Then for all $n\ge1$ and $t>0$,
--   $$
--   \mathbb P\Big\{\exists f\in\mathrm{conv}(\mathcal H):\ P\{\tilde f\le0\}>\inf_{\delta\in(0,1]}\Big[P_n\varphi\big(\tilde f/\delta\big)+\frac{8L}{\delta}R_n(\mathcal H)+\Big(\frac{\log\log_2(2\delta^{-1})}{n}\Big)^{1/2}\Big]+\frac t{\sqrt n}\Big\}\le2e^{-2t^2}.
--   $$
--
--   The hull $\mathrm{conv}(\mathcal H)$ is in general uncountable and much richer than $\mathcal H$. Nevertheless, the bound depends on it only through $R_n(\mathcal H)$. For example, for voting classifiers built from a VC class the margin bound does not depend on the number of base classifiers combined.
--
--   **Formalization Note** The labels are encoded as `Bool` with $y=1$ for `true` and $y=-1$ for `false`. The probability of the event is the outer measure under the product measure. As in the paper's Section 2, the base class is countable and uniformly bounded. Monotonicity of $\varphi$ is assumed in order to use the dyadic comparison of scales of Theorem 2.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 3, definition of conv(H) and Theorem 12 with its proof, p. 25 (arXiv version); base class countable and uniformly bounded as in Section 2

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset Filter Topology

theorem margin_bound_convex_hull_rademacher {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure (S × Bool)) [IsProbabilityMeasure P] (H : ι → S → ℝ)
    (hHm : ∀ j, Measurable (H j)) (hHb : ∃ B : ℝ, ∀ j x, |H j x| ≤ B)
    (φ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hφa : Antitone φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ L * |x - y|)
    (hind : ∀ x, Set.indicator (Set.Iic (0 : ℝ)) 1 x ≤ φ x)
    (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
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
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) *
          ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1 / δ) + 8 * L / δ * Rn +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + t / Real.sqrt n} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) := by sorry

end FoundationsML.MultiClass
