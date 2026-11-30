-- Prove2me | Theorems.hex_c2.hex_ac.Thm_FoundationsML_MultiClass_conditional_error_uniform_deviation_bound
-- name    : FoundationsML.MultiClass.conditional_error_uniform_deviation_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:30:15.666422+00:00
-- url     : https://prove2.me/theorems/c2acdf8b-621c-5da6-98ee-0469a8ca9f76
-- title:
--   Uniform bound $\epsilon_A(T)\le\hat\epsilon_A(T)+\sqrt{((|A|+|T|)\ln2+\ln(1/\delta))/(2|S_A|)}$ on conditional errors (Mansour–McAllester, Lemma 4)
-- statement:
--   This is Lemma 4 of Mansour and McAllester, *Generalization Bounds for Decision Trees* (COLT 2000). It is a uniform deviation bound for the error of every concept on the conditional distribution induced by every predicate, with the deviation measured by the size of the subsample satisfying the predicate.
--
--   Let $S=(Z_1,\dots,Z_m)$ be a sample of independent random examples, each with distribution $D$ on $\mathcal Z$. Let $\mathcal A$ be a countable class of measurable predicates $A\subseteq\mathcal Z$ (for instance the path predicates of decision-tree nodes) and $\mathcal T$ a countable class of concepts (for instance decision trees), each concept $T$ given by its measurable error set $E_T\subseteq\mathcal Z$. Each predicate and each concept is encoded by a bit string, of length $|A|$ or $|T|$, and
--   $$
--   \sum_{A\in\mathcal A}2^{-|A|}\le1,\qquad\sum_{T\in\mathcal T}2^{-|T|}\le1 .
--   $$
--   For $A\in\mathcal A$ and $T\in\mathcal T$ define:
--
--   1. $|S_A|=\sum_i\mathbf 1[Z_i\in A]$, the number of sample points satisfying $A$;
--   2. $\epsilon_A(T)=D(A\cap E_T)/D(A)$, the error of $T$ on the distribution induced by $A$;
--   3. $\hat\epsilon_A(T)=\bigl|\{i: Z_i\in A\cap E_T\}\bigr|/|S_A|$, its empirical counterpart on $S_A$.
--
--   **Theorem.** For every $\delta\in(0,1]$, with probability at least $1-\delta$, every $A\in\mathcal A$ with $|S_A|>0$ and every $T\in\mathcal T$ satisfy
--   $$
--   \epsilon_A(T)\le\hat\epsilon_A(T)+\sqrt{\frac{(|A|+|T|)\ln2+\ln(1/\delta)}{2|S_A|}} .
--   $$
--   Formally, the probability that some pair $(A,T)$ with $|S_A|>0$ violates this inequality is at most $\delta$.
--
--   The deviation scales with the local sample size $|S_A|$, not with $|S|$. This is what makes the root-fragment bound of the source (Theorem 3) adapt to the structure of the tree: in formula (2) of its proof, $A$ is the path to a leaf $v$ and $T$ the subtree $T_v$.
--
--   **Formalization Note** The sample is a family `Z : Fin m → Ω → 𝒵` that is mutually independent (`iIndepFun`) with `P.map (Z i) = D` and $D$ a probability measure. The source conditions on $|S_A|=n$. The proof here instead decomposes the event over the index set $\{i:Z_i\in A\}$ and uses independence, which gives the same bound $\Pr[|S_A|=n]\cdot\delta2^{-|A|-|T|}$ for each $n$. The failure event need not be measurable; its outer measure is bounded.
-- source:
--   Mansour and McAllester, Generalization Bounds for Decision Trees, COLT 2000, pp. 69-74, https://www.learningtheory.org/colt2000/papers/MansourMcAllester.pdf, Section 4, Lemma 4 and its proof (conditioning on |S_A| = n), p. 72 (a similar lemma appears in Kearns-Mansour 1998)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset in
theorem conditional_error_uniform_deviation_bound {Ω 𝒵 𝒜 𝒯 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵] [Countable 𝒜]
    [Countable 𝒯] (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ) (Z : Fin m → Ω → 𝒵)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P) (D : Measure 𝒵) [IsProbabilityMeasure D]
    (hD : ∀ i, P.map (Z i) = D)
    (pred : 𝒜 → Set 𝒵) (hpred : ∀ A, MeasurableSet (pred A)) (lenA : 𝒜 → ℕ)
    (hksA : Summable (fun A => (2 : ℝ) ^ (-(lenA A : ℝ))))
    (hkA : ∑' A, (2 : ℝ) ^ (-(lenA A : ℝ)) ≤ 1)
    (err : 𝒯 → Set 𝒵) (herr : ∀ T, MeasurableSet (err T)) (lenT : 𝒯 → ℕ)
    (hksT : Summable (fun T => (2 : ℝ) ^ (-(lenT T : ℝ))))
    (hkT : ∑' T, (2 : ℝ) ^ (-(lenT T : ℝ)) ≤ 1)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    -- `|S_A| = ∑ᵢ 1[Zᵢ ∈ A]`, `ε̂_A(T) = |{i : Zᵢ ∈ A ∩ err T}| / |S_A|`,
    -- `ε_A(T) = D(A ∩ err T) / D(A)`
    P {ω | ∃ A T, 0 < ∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω) ∧
        (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω) *
            (err T).indicator (fun _ => (1 : ℝ)) (Z i ω)) /
          (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) +
        Real.sqrt (((lenA A + lenT T) * Real.log 2 + Real.log (1 / δ)) /
          (2 * ∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω))) <
        D.real (pred A ∩ err T) / D.real (pred A)} ≤ ENNReal.ofReal δ := by sorry

end FoundationsML.MultiClass
