-- Prove2me | Theorems.hex_77.hex_88.Thm_PhyloCSP_lemma_9_3
-- name    : PhyloCSP.lemma_9_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:19:36.304929+00:00
-- url     : https://prove2.me/theorems/77883d1e-4569-55c4-a258-7a388d7026a4
-- title:
--   Lemma 9.3 — the induced total preorder is exchangeable
-- statement:
--   This is Lemma 9.3 of the paper: the total preorder induced by an invariant random order is exchangeable.
--
--   Let $\mathbb Z$ be the leaf set of the Fraïssé limit $\mathcal F=(\mathbb Z,C)$ of finite binary tree structures, and let $<$ be a random strict total order on $\mathbb Z$ whose distribution is invariant under $\mathrm{Aut}(\mathcal F)$. Define the random relations
--
--   1. $x\sim y$ if $x=y$, or if for every leaf $a$ with $C(a;x,y)$ we have $a<x \iff a<y$ (eq. (9));
--   2. $x\prec y$ if $x<y$ and $x\not\sim y$.
--
--   Then for any $n$ and any two lists $x_1,\dots,x_n$ and $x'_1,\dots,x'_n$ of distinct leaves,
--   $$
--   \Bigl(\mathbf 1[x_a\sim x_b],\ \mathbf 1[x_a\prec x_b]\Bigr)_{a,b\le n}\ \overset{d}{=}\ \Bigl(\mathbf 1[x'_a\sim x'_b],\ \mathbf 1[x'_a\prec x'_b]\Bigr)_{a,b\le n}.
--   $$
--   That is, the joint law of $\sim$ and $\prec$ is invariant under every permutation of $\mathbb Z$, not only under the automorphisms of $\mathcal F$.
--
--   This exchangeability lets one apply de Finetti-type arguments to the comparisons with a fixed leaf. In the paper it yields the existence of the rank limits in Lemma 9.4.
--
--   **Formalization Note** The random order is a measurable map $\omega\mapsto{}$`lt ω` into Boolean relations, and every realisation is a strict total order. Invariance means equality of the laws of $(a,b)\mapsto (g a<g b)$ and $(a,b)\mapsto(a<b)$ for $g\in\mathrm{Aut}(\mathcal F)$. The lists are injective maps $\mathrm{Fin}\,n\to\mathbb Z$.
-- source:
--   Makarychev, Approximation Algorithms for Satisfiable Phylogenetic CSPs, STOC 2027 submission #1123, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1123.pdf, Section 9.1, Lemma 9.3 with its proof, p.27 (with eq. (9), p.26)

import Mathlib
import Definitions.hex_ca.hex_59.Def_PhyloCSP_AutF
import Definitions.hex_22.hex_37.Def_PhyloCSP_RankRelations

set_option autoImplicit false

open MeasureTheory

namespace PhyloCSP

open Classical in
theorem lemma_9_3 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (lt : Ω → Z → Z → Bool) (hmeas : Measurable lt)
    (horder : ∀ ω, IsStrictTotalOrder Z (fun a b => lt ω a b = true))
    (hinv : ∀ g ∈ AutF, P.map (fun ω a b => lt ω (g a) (g b)) = P.map lt)
    (n : ℕ) (k k' : Fin n → Z) (hk : Function.Injective k) (hk' : Function.Injective k') :
    P.map (fun ω (a b : Fin n) =>
        (decide (simRel (lt ω) (k a) (k b)), decide (precRel (lt ω) (k a) (k b)))) =
      P.map (fun ω (a b : Fin n) =>
        (decide (simRel (lt ω) (k' a) (k' b)), decide (precRel (lt ω) (k' a) (k' b)))) := by sorry

end PhyloCSP
