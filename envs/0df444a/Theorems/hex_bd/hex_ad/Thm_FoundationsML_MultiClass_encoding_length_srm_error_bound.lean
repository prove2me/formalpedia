-- Prove2me | Theorems.hex_bd.hex_ad.Thm_FoundationsML_MultiClass_encoding_length_srm_error_bound
-- name    : FoundationsML.MultiClass.encoding_length_srm_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:12:03.737853+00:00
-- url     : https://prove2.me/theorems/bdad1886-cb19-52ac-9014-a16f4bf81827
-- title:
--   Naive SRM bound $\epsilon(T)\le\hat\epsilon(T)+\sqrt{((\ln 2)|T|+\ln(1/\delta))/(2|S|)}$ for all concepts of a Kraft-weighted countable class (Mansour–McAllester, Lemmas 1–2, formula (1))
-- statement:
--   This is the naive structural-risk-minimization bound, formula (1) and Lemma 2 of Mansour and McAllester, *Generalization Bounds for Decision Trees* (COLT 2000), obtained from the additive Chernoff bound (their Lemma 1) and a union bound.
--
--   Let $(\Omega,P)$ be a probability space and $S=(Z_1,\dots,Z_m)$, with $m\ge1$, a sample of independent random examples, each with distribution $D$ on a measurable space $\mathcal Z$. Let $\mathcal T$ be a countable class of concepts (for instance decision trees), each $T$ encoded by a bit string of length $|T|\in\mathbb N$, with Kraft weights satisfying
--   $$
--   \sum_{T\in\mathcal T}2^{-|T|}\le1 ,
--   $$
--   as for any prefix-free encoding. For each $T$ let $E_T\subseteq\mathcal Z$ be the measurable set of examples on which $T$ errs. Write
--   $$
--   \epsilon(T)=D(E_T),\qquad \hat\epsilon(T)=\frac1m\sum_{i=1}^m\mathbf 1[Z_i\in E_T]
--   $$
--   for the true and the training error.
--
--   **Theorem.** For every $\delta\in(0,1]$,
--   $$
--   P\left(\exists T\in\mathcal T:\ \epsilon(T)>\hat\epsilon(T)+\sqrt{\frac{(\ln2)|T|+\ln(1/\delta)}{2m}}\right)\le\delta .
--   $$
--   Equivalently, with probability at least $1-\delta$, every concept satisfies $\epsilon(T)\le\hat\epsilon(T)+\sqrt{((\ln2)|T|+\ln(1/\delta))/(2|S|)}$.
--
--   The bound trades training error against encoding length and justifies selecting a concept that minimizes its right-hand side. Mansour and McAllester call it the *naive penalty* and improve on it for unbalanced decision trees.
--
--   **Formalization Note** The sample is a family `Z : Fin m → Ω → 𝒵` that is mutually independent (`iIndepFun`) with `P.map (Z i) = D` for every `i`. The encoding enters only through the summable Kraft weights $2^{-|T|}$. The failure event need not be measurable; its outer measure is bounded.
-- source:
--   Mansour and McAllester, Generalization Bounds for Decision Trees, COLT 2000, pp. 69-74, https://www.learningtheory.org/colt2000/papers/MansourMcAllester.pdf, Section 2, Lemma 1 (additive Chernoff bound) and Lemma 2 (naive error bound), p. 70, and formula (1), p. 69 (from McAllester 1998)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset in
theorem encoding_length_srm_error_bound {Ω 𝒵 𝒯 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵] [Countable 𝒯]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ) (hm : 0 < m) (Z : Fin m → Ω → 𝒵)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P) (D : Measure 𝒵)
    (hD : ∀ i, P.map (Z i) = D)
    (err : 𝒯 → Set 𝒵) (herr : ∀ T, MeasurableSet (err T)) (len : 𝒯 → ℕ)
    (hks : Summable (fun T => (2 : ℝ) ^ (-(len T : ℝ))))
    (hk : ∑' T, (2 : ℝ) ^ (-(len T : ℝ)) ≤ 1)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    P {ω | ∃ T, (1 / (m : ℝ)) * ∑ i, (err T).indicator (fun _ => (1 : ℝ)) (Z i ω) +
        Real.sqrt ((Real.log 2 * len T + Real.log (1 / δ)) / (2 * m)) < D.real (err T)} ≤
      ENNReal.ofReal δ := by sorry

end FoundationsML.MultiClass
