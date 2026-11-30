-- Prove2me | Theorems.hex_96.hex_bc.Thm_PhyloCSP_sampledOrder_invariant
-- name    : PhyloCSP.sampledOrder_invariant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:46:45.149137+00:00
-- url     : https://prove2.me/theorems/96bc753b-4a29-5929-8dd9-981b8ac672f4
-- title:
--   Sampled convex orders of an invariant random tree are jointly invariant
-- statement:
--   Let $\mathbb Z$ be the leaf set of the Fraïssé limit $\mathcal F$ of finite binary tree structures, and let $D$ be a random ternary relation on $\mathbb Z$ with law $\mu$. Assume that $\mu$ is a transformation of $\mathcal F$, so that almost surely $(\mathbb Z, D)$ is a binary tree structure, and that $\mu$ is invariant under $\mathrm{Aut}(\mathcal F)$.
--
--   Sample countably many *uniform $D$-convex orders* $<_1, <_2, \dots$ as in Section 10.1. Independently of $D$, take fair coins $c(j,(a,b))$. In the $j$-th order, two distinct leaves $x, y$ are compared at their lowest common ancestor $x \vee_D y$: with $(a,b)$ the chosen representative pair of this branchpoint, $x <_j y$ holds iff the statement "$x$ lies in the child cone of $a$" agrees with the coin $c(j,(a,b))$. Then:
--
--   1. the map $(D, c) \mapsto (x <_j y)_{j, x, y}$ is measurable;
--   2. whenever $D$ is a binary tree structure, each $<_j$ is a strict total order on $\mathbb Z$;
--   3. the joint law of the sampled orders is $\mathrm{Aut}(\mathcal F)$-invariant: for every automorphism $g$,
--   $$
--   \bigl(\mathbf 1[g x <_j g y]\bigr)_{j \in \mathbb N,\, x, y \in \mathbb Z} \ \overset{d}{=}\ \bigl(\mathbf 1[x <_j y]\bigr)_{j \in \mathbb N,\, x, y \in \mathbb Z}.
--   $$
--
--   This is the statement of Section 10.1 that "an automorphism $g$ carries the branchpoints of $D$ to those of $gD$ and preserves these independent uniform choices, so the joint distribution of $D$ and the sampled orders is $\mathrm{Aut}(\mathcal F)$-invariant whenever the distribution of $D$ is". It is what allows the classification of jointly invariant orders (Theorem 9.5, Lemma 9.6) to be applied to the sampled orders.
--
--   **Formalization Note** The orders are `sampledOrder D c j` with coins `coinMeasure`, drawn independently of $D$ (product measure $\mu \otimes$ coins). Items 1 and 2 record measurability and the total-order property ("By Section 7.4, this is a $D$-convex total order of $\mathbb Z$").
-- source:
--   Makarychev, Approximation Algorithms for Satisfiable Phylogenetic CSPs, STOC 2027 submission #1123, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1123.pdf, Section 10.1, pp. 32-33 (sampling of uniform D-convex orders and the invariance remark before Lemma 10.1)

import Mathlib
import Definitions.hex_5f.hex_65.Def_PhyloCSP_TransformationOfF
import Definitions.hex_2b.hex_34.Def_PhyloCSP_sampledOrder

set_option autoImplicit false

open MeasureTheory

namespace PhyloCSP

open Classical in
theorem sampledOrder_invariant (μ : Measure (Z → Z → Z → Bool)) (hμ : IsTransformationOfF μ)
    (hinv : IsAutInvariant μ) :
    haveI : IsProbabilityMeasure μ := hμ.1
    Measurable (fun ω : (Z → Z → Z → Bool) × (ℕ × (Z × Z) → Bool) =>
      fun (j : ℕ) (a b : Z) => decide (sampledOrder ω.1 ω.2 j a b)) ∧
    (∀ D : Z → Z → Z → Bool, IsTreeRel D → ∀ (c : ℕ × (Z × Z) → Bool) (j : ℕ),
      IsStrictTotalOrder Z (sampledOrder D c j)) ∧
    ∀ g ∈ AutF,
      (μ.prod coinMeasure).map (fun ω j a b => decide (sampledOrder ω.1 ω.2 j (g a) (g b))) =
        (μ.prod coinMeasure).map (fun ω j a b => decide (sampledOrder ω.1 ω.2 j a b)) := by sorry

end PhyloCSP
