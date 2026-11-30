-- Prove2me | Theorems.hex_5d.hex_fc.Thm_FoundationsML_MultiClass_rademacher_max_class_bound_bounded_class
-- name    : FoundationsML.MultiClass.rademacher_max_class_bound_bounded_class
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:11:40.656871+00:00
-- url     : https://prove2.me/theorems/5dfc7df8-0991-5de2-9345-06deb5d54e5d
-- title:
--   KP Lemma 2 for bounded classes: $\mathbb E\sup_{\mathcal H(l+1)}|R_n|\le2(l+1)\,\mathbb E\sup_{\mathcal H}|R_n|$
-- statement:
--   This is Lemma 2 of Koltchinskii and Panchenko, together with the positive-part inequality (5.1) from its proof, stated for an arbitrary **bounded** (possibly infinite) class of functions rather than a finite one.
--
--   Let $n\ge0$, let $\varepsilon_1,\dots,\varepsilon_n$ be independent Rademacher signs (each $\pm1$ with probability $1/2$), and let $V\subseteq\mathbb R^n$ be a nonempty bounded set; each $v\in V$ plays the role of a function evaluated at $n$ sample points, $v=(f(X_1),\dots,f(X_n))$. For an integer $l\ge0$ and $v^{(0)},\dots,v^{(l)}\in V$, write $v^{(0)}\vee\dots\vee v^{(l)}$ for the coordinatewise maximum, which corresponds to the class
--   $$
--   \mathcal H(l+1)=\{f_0\vee\dots\vee f_l:\ f_r\in\mathcal H\}
--   $$
--   of pointwise maxima of $l+1$ functions. Then
--
--   1. (inequality (5.1))
--   $$
--   \mathbb E\sup_{v^{(0)},\dots,v^{(l)}\in V}\Big(\sum_{i=1}^n\varepsilon_i\max_{r\le l}v^{(r)}_i\Big)_+\ \le\ (l+1)\,\mathbb E\sup_{v\in V}\Big(\sum_{i=1}^n\varepsilon_iv_i\Big)_+ ;
--   $$
--   2. (Lemma 2)
--   $$
--   \mathbb E\sup_{v^{(0)},\dots,v^{(l)}\in V}\Big|\sum_{i=1}^n\varepsilon_i\max_{r\le l}v^{(r)}_i\Big|\ \le\ 2(l+1)\,\mathbb E\sup_{v\in V}\Big|\sum_{i=1}^n\varepsilon_iv_i\Big| .
--   $$
--
--   In words: the Rademacher complexity of the class of maxima of $l+1$ functions from $\mathcal H$ is at most $2(l+1)$ times the Rademacher complexity of $\mathcal H$. This is the step used in the paper to control the complexity of the margin functions $(x,y)\mapsto h(x,y)-\max_{y'\ne y}h(x,y')$ of multi-class classifiers. Here the suprema are genuine suprema over the whole (infinite) class, as in the paper, so the result applies directly to classes of hypotheses such as linear functions with bounded weights.
--
--   **Formalization Note** The expectation over the signs is the average over all $2^n$ sign vectors $s\in\{\mathrm{true},\mathrm{false}\}^n$, with $\varepsilon_i=1$ if $s_i$ holds and $-1$ otherwise. The suprema are `⨆` (conditionally complete suprema) over $(\mathrm{Fin}(l+1)\to V)$ and $V$, and boundedness of $V$ makes them finite. The finite-class version is the platform theorem `rademacher_max_class_bound`.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 5, Lemma 2 and inequality (5.1) in its proof, pp. 22-24 (arXiv version); stated with genuine suprema over a bounded (possibly infinite) class as in the paper

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem rademacher_max_class_bound_bounded_class {n : ℕ} (l : ℕ) (V : Set (Fin n → ℝ)) (hV : Bornology.IsBounded V) (hne : V.Nonempty) :
    (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, (⨆ c : Fin (l + 1) → V,
        max (∑ i, (if s i then 1 else -1) * univ.sup' univ_nonempty (fun r => (c r : Fin n → ℝ) i)) 0) ≤
      (l + 1) * ((2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        (⨆ v : V, max (∑ i, (if s i then 1 else -1) * (v : Fin n → ℝ) i) 0)) ∧
    (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, (⨆ c : Fin (l + 1) → V,
        |∑ i, (if s i then 1 else -1) * univ.sup' univ_nonempty (fun r => (c r : Fin n → ℝ) i)|) ≤
      2 * (l + 1) * ((2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        (⨆ v : V, |∑ i, (if s i then 1 else -1) * (v : Fin n → ℝ) i|)) := by sorry

end FoundationsML.MultiClass
