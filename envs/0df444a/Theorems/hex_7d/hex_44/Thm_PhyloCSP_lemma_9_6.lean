-- Prove2me | Theorems.hex_7d.hex_44.Thm_PhyloCSP_lemma_9_6
-- name    : PhyloCSP.lemma_9_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:45:22.920051+00:00
-- url     : https://prove2.me/theorems/7d44ab55-6415-5ef2-a8c1-cfd67284086d
-- title:
--   Lemma 9.6 — conditional independence of colors and states
-- statement:
--   This is Lemma 9.6 of the paper, stated for an arbitrary jointly invariant family of colors and states.
--
--   Let $\mathbb Z$ be the leaf set of the Fraïssé limit $\mathcal F$, let $K$ be a standard Borel space, and let $S=\{0,1\}^{\mathbb N\times\mathbb N}$ with the flip $\bar s(i)=1-s(i)$. Let $(U_x)_{x\in\mathbb Z}$ be random colors in $K$ and let $(R_{a,b})_{a,b\in\mathbb Z}$ be random states in $S$. Read $R_{a,b}$ as the state at the branchpoint $a\vee b$ with the child cone of $a$ named first. Assume:
--
--   1. *(invariance)* for every automorphism $g$ of $\mathcal F$, the family $\bigl((U_{gx})_x,(R_{ga,gb})_{a,b}\bigr)$ has the same joint law as $\bigl((U_x)_x,(R_{a,b})_{a,b}\bigr)$;
--   2. *(states live on branchpoints)* almost surely, whenever $a\ne b$, $a'\ne b'$ and $a\vee b=a'\vee b'$, we have $R_{a',b'}=R_{a,b}$ if $a'$ lies in the child cone of $a$ (that is, $a'=a$ or $a\vee a'<a\vee b$), and $R_{a',b'}=\overline{R_{a,b}}$ otherwise.
--
--   Then there are random probability distributions $\alpha$ on $K$ and $\nu$ on $S$, with $\nu$ centrally symmetric (invariant under the flip), such that, conditionally on $(\alpha,\nu)$, the colors at distinct leaves are iid with law $\alpha$, the states at distinct branchpoints are iid with law $\nu$, and the colors and states are independent. Precisely, for distinct leaves $x_1,\dots,x_n$, pairs $(a_k,b_k)$ with $a_k\ne b_k$ and pairwise distinct branchpoints $a_k\vee b_k$ ($k=1,\dots,m$), measurable sets $A_i\subseteq K$, $B_k\subseteq S$, and a measurable set $W$ of parameter values,
--   $$
--   P\bigl((\alpha,\nu)\in W,\ U_{x_i}\in A_i\ \forall i,\ R_{a_k,b_k}\in B_k\ \forall k\bigr)=\int_{\{(\alpha,\nu)\in W\}}\prod_{i=1}^n\alpha(A_i)\prod_{k=1}^m\nu(B_k)\,dP.
--   $$
--
--   In the paper the colors are the combined rank vectors of a jointly invariant sequence of orders and the states are the cone orientations of the associated convex orders. Together with Theorem 9.5, the lemma describes the joint law of all orders through the parameter $(\alpha,\nu)$.
--
--   **Formalization Note** Branchpoints are the vertices $a\vee b$ = `leafJoin` of the concrete Fraïssé limit; $a\vee a'<a\vee b$ is the ancestry order `VtxLt`. Indexing states by ordered pairs carries the cone names along with automorphisms, as in the paper's first bullet on p.31.
-- source:
--   Makarychev, Approximation Algorithms for Satisfiable Phylogenetic CSPs, STOC 2027 submission #1123, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1123.pdf, Section 9.3, Lemma 9.6 with its proof, pp. 30-32

import Mathlib
import Definitions.hex_ca.hex_59.Def_PhyloCSP_AutF
import Definitions.hex_6a.hex_72.Def_PhyloCSP_ruleZ

set_option autoImplicit false

open MeasureTheory

namespace PhyloCSP

theorem lemma_9_6 {Ω K : Type} [MeasurableSpace Ω] [MeasurableSpace K] [StandardBorelSpace K]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → Z → K) (R : Ω → Z → Z → ℕ × ℕ → Bool) (hU : Measurable U) (hR : Measurable R)
    (hinv : ∀ g ∈ AutF,
      P.map (fun ω => ((fun x => U ω (g x)), (fun a b => R ω (g a) (g b)))) =
        P.map (fun ω => (U ω, R ω)))
    (hcompat : ∀ᵐ ω ∂P, ∀ a b a' b' : Z, a ≠ b → a' ≠ b' →
      leafJoin (zSet a) (zSet b) = leafJoin (zSet a') (zSet b') →
      R ω a' b' = if a = a' ∨ VtxLt (leafJoin (zSet a) (zSet a')) (leafJoin (zSet a) (zSet b))
        then R ω a b else fun i => !(R ω a b i)) :
    ∃ (α : Ω → Measure K) (ν : Ω → Measure (ℕ × ℕ → Bool)),
      Measurable α ∧ Measurable ν ∧
      (∀ ω, IsProbabilityMeasure (α ω)) ∧ (∀ ω, IsProbabilityMeasure (ν ω)) ∧
      (∀ ω, (ν ω).map (fun s i => !s i) = ν ω) ∧
      ∀ (n m : ℕ) (x : Fin n ↪ Z) (p : Fin m → Z × Z), (∀ k, (p k).1 ≠ (p k).2) →
        (∀ k l, k ≠ l → leafJoin (zSet (p k).1) (zSet (p k).2) ≠
          leafJoin (zSet (p l).1) (zSet (p l).2)) →
        ∀ (A : Fin n → Set K) (B : Fin m → Set (ℕ × ℕ → Bool)),
          (∀ i, MeasurableSet (A i)) → (∀ k, MeasurableSet (B k)) →
          ∀ W : Set (Measure K × Measure (ℕ × ℕ → Bool)), MeasurableSet W →
            P {ω | (α ω, ν ω) ∈ W ∧ (∀ i, U ω (x i) ∈ A i) ∧ ∀ k, R ω (p k).1 (p k).2 ∈ B k} =
              ∫⁻ ω in {ω | (α ω, ν ω) ∈ W}, (∏ i, α ω (A i)) * ∏ k, ν ω (B k) ∂P := by sorry

end PhyloCSP
