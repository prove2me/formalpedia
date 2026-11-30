-- Prove2me | Theorems.hex_b1.hex_6e.Thm_FoundationsML_MultiClass_decision_tree_root_fragment_generalization_bound
-- name    : FoundationsML.MultiClass.decision_tree_root_fragment_generalization_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:37:27.927437+00:00
-- url     : https://prove2.me/theorems/b16e6f12-9739-5cab-b612-4224b833a42e
-- title:
--   Root-fragment generalization bound for decision trees, uniform over trees and root fragments, with constant $3/\sqrt2$ (Mansour–McAllester, Theorem 3, corrected)
-- statement:
--   This is the main theorem (Theorem 3) of Mansour and McAllester, *Generalization Bounds for Decision Trees* (COLT 2000), with the constant that the paper's proof actually yields.
--
--   Let $S=(Z_1,\dots,Z_m)$, with $m\ge1$, be a sample of independent random examples, each with distribution $D$ on $\mathcal Z$. Let $\mathcal A$ be a countable class of measurable path predicates $A$ and $\mathcal T$ a countable class of subtrees $T$, each subtree given by its measurable error set $E_T$. Each is encoded by a bit string of length $|A|$ or $|T|$, with Kraft weights $\sum_A2^{-|A|}\le1$ and $\sum_T2^{-|T|}\le1$. Write $|S_A|=\sum_i\mathbf 1[Z_i\in A]$.
--
--   A **root fragment** $R$ of a decision tree is described by its finite set of leaves $v=(A_v,T_v)$. Here $A_v$ is the path predicate of the leaf, and the path predicates partition $\mathcal Z$; $T_v$ is the subtree of the full tree hanging below $v$. The full tree errs exactly on
--   $$
--   E_R=\bigcup_{v\in R}(A_v\cap E_{T_v}),
--   $$
--   so its true error is $\epsilon(T)=D(E_R)$ and its training error is $\hat\epsilon(T)=\frac1m\bigl|\{i:Z_i\in E_R\}\bigr|$.
--
--   **Theorem.** Let $\delta\in(0,1]$ and $L=\ln(2/\delta)$. With probability at least $1-\delta$ over the sample, every root fragment $R$ all of whose leaves are reached by the sample ($|S_v|=|S_{A_v}|>0$) satisfies
--   $$
--   \epsilon(T)-\hat\epsilon(T)\le\sum_{v\in R}\frac{|S_v|}{|S|}\left(\sqrt{\frac{(\ln2)|T_v|}{2|S_v|}}+\Bigl(\sqrt{2\ln2}+\sqrt{\tfrac{\ln2}{2}}\Bigr)\sqrt{\frac{|A_v|}{|S_v|}}+2\ln2\,\frac{|A_v|}{|S_v|}+\frac{2L}{|S_v|}+\frac{3}{\sqrt2}\sqrt{\frac{L}{|S_v|}}\right).
--   $$
--   In particular, $\epsilon(T)\le\hat\epsilon(T)+\min_Rf(T,S,R,\delta)$, where $f$ is the penalty of the source with the coefficient $2$ of $\sqrt{\ln(2/\delta)/|S_v|}$ replaced by $3/\sqrt2$.
--
--   The bound depends on the tree through the sizes $|T_v|$ and $|A_v|$, and on the sample through the local counts $|S_v|$. For unbalanced trees it is much smaller than the naive bound $\sqrt{((\ln2)|T|+\ln(1/\delta))/(2|S|)}$. The best root fragment can be found by the bottom-up recursion of Theorem 9 (`decision_tree_optimal_root_fragment_recursion`).
--
--   **Formalization Note** Trees and root fragments are represented by finite sets of (path predicate, subtree) pairs with disjoint, covering predicates, rather than by an inductive tree type. The statement is uniform over all such families. The source states the coefficient $2$; its proof gives $\sqrt2+1/\sqrt2=3/\sqrt2$, and the step with $2$ is false (`decision_tree_root_fragment_leaf_combination_claim`). The failure event need not be measurable; its outer measure is bounded.
-- source:
--   Mansour and McAllester, Generalization Bounds for Decision Trees, COLT 2000, pp. 69-74, https://www.learningtheory.org/colt2000/papers/MansourMcAllester.pdf, Section 3, Theorem 3 (p. 71), proof in Section 4 (pp. 72-73) via Lemma 4, Corollary 8 and formulas (2)-(3); the coefficient 2 of sqrt(ln(2/delta)/|S_v|) is replaced by 3/sqrt(2), which is what the proof yields

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset in
theorem decision_tree_root_fragment_generalization_bound {Ω 𝒵 𝒜 𝒯 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵] [Countable 𝒜]
    [Countable 𝒯] (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ) (hm : 0 < m)
    (Z : Fin m → Ω → 𝒵) (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P)
    (D : Measure 𝒵) [IsProbabilityMeasure D] (hD : ∀ i, P.map (Z i) = D)
    (pred : 𝒜 → Set 𝒵) (hpred : ∀ A, MeasurableSet (pred A)) (lenA : 𝒜 → ℕ)
    (hksA : Summable (fun A => (2 : ℝ) ^ (-(lenA A : ℝ))))
    (hkA : ∑' A, (2 : ℝ) ^ (-(lenA A : ℝ)) ≤ 1)
    (err : 𝒯 → Set 𝒵) (herr : ∀ T, MeasurableSet (err T)) (lenT : 𝒯 → ℕ)
    (hksT : Summable (fun T => (2 : ℝ) ^ (-(lenT T : ℝ))))
    (hkT : ∑' T, (2 : ℝ) ^ (-(lenT T : ℝ)) ≤ 1)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    -- `S A ω = |S_A|`, the number of sample points satisfying the path predicate `A`
    let S : 𝒜 → Ω → ℝ := fun A ω => ∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)
    let L : ℝ := Real.log (2 / δ)
    -- a root fragment is a finite set of leaves `v = (A_v, T_v)` whose path predicates partition
    -- the domain; the tree errs exactly on `⋃ v, A_v ∩ err T_v`
    P {ω | ∃ R : Finset (𝒜 × 𝒯),
        (∀ v ∈ R, ∀ w ∈ R, v ≠ w → Disjoint (pred v.1) (pred w.1)) ∧
        (∀ z, ∃ v ∈ R, z ∈ pred v.1) ∧
        (∀ v ∈ R, 0 < S v.1 ω) ∧
        ∑ v ∈ R, S v.1 ω / m * (Real.sqrt (Real.log 2 * lenT v.2 / (2 * S v.1 ω)) +
            (Real.sqrt (2 * Real.log 2) + Real.sqrt (Real.log 2 / 2)) *
              Real.sqrt (lenA v.1 / S v.1 ω) +
            2 * Real.log 2 * (lenA v.1 / S v.1 ω) + 2 * L / S v.1 ω +
            3 / Real.sqrt 2 * Real.sqrt (L / S v.1 ω)) <
          D.real (⋃ v ∈ R, pred v.1 ∩ err v.2) -
            (1 / (m : ℝ)) * ∑ i, (⋃ v ∈ R, pred v.1 ∩ err v.2).indicator (fun _ => (1 : ℝ)) (Z i ω)} ≤
      ENNReal.ofReal δ := by sorry

end FoundationsML.MultiClass
