-- Prove2me | Theorems.hex_89.hex_90.Thm_FoundationsML_MultiClass_predicate_class_relative_reach_bound
-- name    : FoundationsML.MultiClass.predicate_class_relative_reach_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:31:06.595377+00:00
-- url     : https://prove2.me/theorems/8990cb68-2749-5c33-8605-518a19dd124f
-- title:
--   Uniform relative bound on reach probabilities over a Kraft-weighted predicate class (Mansour–McAllester, Corollaries 7–8)
-- statement:
--   This is Corollary 8, together with Corollary 7, of Mansour and McAllester, *Generalization Bounds for Decision Trees* (COLT 2000). It is a uniform relative-deviation bound for the probabilities of all predicates in a countable class, used for the reach probabilities of the nodes of a decision tree.
--
--   Let $S=(Z_1,\dots,Z_m)$, with $m\ge1$, be a sample of independent random examples, each with distribution $D$ on $\mathcal Z$. Let $\mathcal A$ be a countable class of measurable predicates $A\subseteq\mathcal Z$ (for instance the path predicates of decision-tree nodes), each encoded by a bit string of length $|A|$, with
--   $$
--   \sum_{A\in\mathcal A}2^{-|A|}\le1 .
--   $$
--   For $A\in\mathcal A$ write:
--
--   1. $p_A=D(A)$ for its probability;
--   2. $|S_A|=\sum_i\mathbf 1[Z_i\in A]$ for the number of sample points satisfying it;
--   3. $\hat p_A=|S_A|/m$ for its empirical probability.
--
--   **Theorem.** For every $\delta\in(0,1]$, with probability at least $1-\delta$, every $A\in\mathcal A$ satisfies $S_A=\emptyset$ or
--   $$
--   p_A-\hat p_A\le\hat p_A\left[\sqrt{\frac{2(|A|\ln2+\ln(1/\delta))}{|S_A|}}+\frac{2(|A|\ln2+\ln(1/\delta))}{|S_A|}\right].
--   $$
--   Formally, the probability of the event that some $A$ has $|S_A|>0$ and violates this inequality is at most $\delta$.
--
--   In the proof of the main theorem (Theorem 3) this is formula (3). It controls $p_v-\hat p_v$ for every leaf $v$ of a root fragment, relative to its empirical mass, so that leaves reached by few examples cost little.
--
--   **Formalization Note** The sample is a family `Z : Fin m → Ω → 𝒵` that is mutually independent with `P.map (Z i) = D`. The count $|S_A|$ is written as a sum of indicators. The failure event need not be measurable; its outer measure is bounded.
-- source:
--   Mansour and McAllester, Generalization Bounds for Decision Trees, COLT 2000, pp. 69-74, https://www.learningtheory.org/colt2000/papers/MansourMcAllester.pdf, Section 4, Corollary 7 (p. 72) and Corollary 8 with its union-bound proof (p. 73)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset in
theorem predicate_class_relative_reach_bound {Ω 𝒵 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵] [Countable 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ) (hm : 0 < m) (Z : Fin m → Ω → 𝒵)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P) (D : Measure 𝒵)
    (hD : ∀ i, P.map (Z i) = D)
    (pred : 𝒜 → Set 𝒵) (hpred : ∀ A, MeasurableSet (pred A)) (len : 𝒜 → ℕ)
    (hks : Summable (fun A => (2 : ℝ) ^ (-(len A : ℝ))))
    (hk : ∑' A, (2 : ℝ) ^ (-(len A : ℝ)) ≤ 1)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    -- `k_A = |S_A| = ∑ᵢ 1[Zᵢ ∈ A]` is the number of sample points satisfying `A`, `p̂_A = k_A / m`
    P {ω | ∃ A, 0 < (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) ∧
        ((∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) / (m : ℝ)) *
          (Real.sqrt (2 * (len A * Real.log 2 + Real.log (1 / δ)) /
              (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω))) +
            2 * (len A * Real.log 2 + Real.log (1 / δ)) /
              (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω))) <
          D.real (pred A) - (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) / (m : ℝ)} ≤
      ENNReal.ofReal δ := by sorry

end FoundationsML.MultiClass
