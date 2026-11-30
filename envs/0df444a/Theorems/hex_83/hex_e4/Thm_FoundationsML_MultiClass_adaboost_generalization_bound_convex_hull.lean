-- Prove2me | Theorems.hex_83.hex_e4.Thm_FoundationsML_MultiClass_adaboost_generalization_bound_convex_hull
-- name    : FoundationsML.MultiClass.adaboost_generalization_bound_convex_hull
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:14:59.427547+00:00
-- url     : https://prove2.me/theorems/83e45cd5-b534-5612-b8b2-b8bc2fc98d2d
-- title:
--   AdaBoost: w.p. $\ge1-\alpha$, $P\{\tilde f_S\le0\}\le\prod_k2\sqrt{e_k(1-e_k)}+8(\log Q\vee1)R_n(\mathcal H)+\cdots$ (KP Example, Sec. 5)
-- statement:
--   This is the generalization bound for AdaBoost derived from Theorem 12 in the Example on pp. 26–27 of Koltchinskii and Panchenko. The generalization error of the normalized AdaBoost classifier is bounded by the product of the training-error factors $2\sqrt{e_k(1-e_k)}$ plus a complexity term involving only the Rademacher average of the base class.
--
--   Let $\mathcal H=\{h_j:j\in\iota\}$ be a countable family of measurable classifiers $h:S\to\{-1,1\}$. Labelled examples $Z_i=(X_i,Y_i)\in S\times\{-1,1\}$, $i=1,\dots,n$, are i.i.d. with law $P$. AdaBoost runs $N$ rounds on the sample $Z=(Z_1,\dots,Z_n)$. At round $k$ the weak learner returns a base classifier $h_k\in\mathcal H$, which may depend on $Z$ in an arbitrary way. Let $e_k$ be its weighted training error under AdaBoost's weights, $\alpha_k=\frac12\log\frac{1-e_k}{e_k}$, and let
--   $$
--   f_Z=\frac{\sum_{k=1}^N\alpha_kh_k}{\sum_{k=1}^N\alpha_k}
--   $$
--   be the normalized output. Assume that $0<e_k\le\frac12$ for every round and that $e_k<\frac12$ for at least one round. Write
--   $$
--   Q=\prod_{k=1}^N\sqrt{\frac{1-e_k}{e_k}},\qquad R_n(\mathcal H)=\mathbb E\sup_{h\in\mathcal H}\Big|\frac1n\sum_{i=1}^n\varepsilon_ih(X_i)\Big| .
--   $$
--   Then for every $\alpha\in(0,1)$, with probability at least $1-\alpha$,
--   $$
--   P\{yf_Z(x)\le0\}\le\prod_{k=1}^N2\sqrt{e_k(1-e_k)}+8\,(\log Q\vee1)\,R_n(\mathcal H)+\Big(\frac{\log\log_2\big(2(\log Q\vee1)\big)}{n}\Big)^{1/2}+\sqrt{\frac1{2n}\log\frac2\alpha} .
--   $$
--
--   The first term is the familiar bound on AdaBoost's training error. It decays geometrically when the weak learner is uniformly better than random guessing. The bound requires no assumption on how the weak learner selects the base classifiers.
--
--   **Formalization Note** The weak learner is a map `wl` from samples to sequences of indices in $\iota$, so the classifiers $h_k=h_{\mathrm{wl}(Z,k)}$ depend on the sample. Rounds are indexed $t=0,\dots,T-1$. The quantities $e_k$, $\alpha_k$ and $f_Z$ are the platform definitions `AdaBoostEpsilon`, `AdaBoostAlpha` and `AdaBoostNormalizedEnsemble`. The probability is the outer probability.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 5, Example (AdaBoost), final bound obtained from Theorem 12 with delta = (sum alpha_k)^{-1} wedge 1, pp. 26-27 (arXiv version)

import Mathlib
import Definitions.hex_4e.hex_5a.Def_FoundationsML_Boosting_AdaBoostNormalizedEnsemble

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset Filter Topology FoundationsML.Boosting

theorem adaboost_generalization_bound_convex_hull {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure (S × Bool)) [IsProbabilityMeasure P] (H : ι → S → ℝ)
    (hHm : ∀ j, Measurable (H j)) (hH : ∀ j x, H j x = 1 ∨ H j x = -1)
    (n : ℕ) (hn : 0 < n) (T : ℕ) (wl : (Fin n → S × Bool) → ℕ → ι)
    (hε : ∀ Z : Fin n → S × Bool, ∀ t < T,
      0 < AdaBoostEpsilon (fun i => (Z i).1) (fun i => if (Z i).2 then (1 : ℝ) else -1)
        (fun t => H (wl Z t)) t ∧
      AdaBoostEpsilon (fun i => (Z i).1) (fun i => if (Z i).2 then (1 : ℝ) else -1)
        (fun t => H (wl Z t)) t ≤ 1 / 2)
    (hlt : ∀ Z : Fin n → S × Bool, ∃ t < T,
      AdaBoostEpsilon (fun i => (Z i).1) (fun i => if (Z i).2 then (1 : ℝ) else -1)
        (fun t => H (wl Z t)) t < 1 / 2)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    let Rn : ℝ := ∫ Z, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * H j (Z i).1|
        ∂(Measure.pi fun _ : Fin n => P)
    let e : (Fin n → S × Bool) → ℕ → ℝ := fun Z t =>
      AdaBoostEpsilon (fun i => (Z i).1) (fun i => if (Z i).2 then (1 : ℝ) else -1)
        (fun t => H (wl Z t)) t
    let fS : (Fin n → S × Bool) → S → ℝ := fun Z =>
      AdaBoostNormalizedEnsemble (fun i => (Z i).1) (fun i => if (Z i).2 then (1 : ℝ) else -1)
        (fun t => H (wl Z t)) T
    let Q : (Fin n → S × Bool) → ℝ := fun Z =>
      ∏ t ∈ range T, Real.sqrt ((1 - e Z t) / e Z t)
    (Measure.pi fun _ : Fin n => P)
      {Z : Fin n → S × Bool |
        (P {z | (if z.2 then (1 : ℝ) else -1) * fS Z z.1 ≤ 0}).toReal >
        ∏ t ∈ range T, 2 * Real.sqrt (e Z t * (1 - e Z t)) + 8 * max (Real.log (Q Z)) 1 * Rn +
          Real.sqrt (Real.log (Real.logb 2 (2 * max (Real.log (Q Z)) 1)) / n) +
          Real.sqrt (1 / 2 * Real.log (2 / α)) / Real.sqrt n} ≤
      ENNReal.ofReal α := by sorry

end FoundationsML.MultiClass
