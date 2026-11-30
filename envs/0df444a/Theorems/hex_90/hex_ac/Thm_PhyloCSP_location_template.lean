-- Prove2me | Theorems.hex_90.hex_ac.Thm_PhyloCSP_location_template
-- name    : PhyloCSP.location_template
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:33:49.692981+00:00
-- url     : https://prove2.me/theorems/90ac8106-9c36-5746-8a8c-80561b264cac
-- title:
--   Finite templates from sampled colors (Proposition 10.7, Lemmas 11.4–11.5, Corollary 11.6)
-- statement:
--   Let $\alpha$ be a probability law on colors $(\mathbb R\times\mathbb N)^{\mathbb N}$ and $\nu$ a centrally symmetric probability law on states $\{\pm1\}^{\mathbb N\times\mathbb N}$. Assume:
--
--   - **(H)** for every $n$ and every rooted binary tree $T$ on $\{0,\dots,n-1\}$, if colors are drawn iid from $\alpha$ at the leaves and states iid from $\nu$ at the internal nodes, then the never-in-the-middle relation $\Psi_T$ (`psiRel`) is almost surely a binary tree structure.
--
--   Let $N\ge1$ and draw $N$ colors $v_1,\dots,v_N$ iid from $\alpha$. Almost surely the following finite template exists. There are a template $B$ with at most $2N$ vertices, a location $\mathrm{loc}(i)\in L(B)\sqcup E(B)$ for every index $i$, and, for each template edge $e$, a state coordinate $c(e)\in\mathbb N\times\mathbb N$ together with a flip bit $f(e)$. These have the following property.
--
--   For every finite leaf set $S\subset\mathbb N$, every input tree $T$ on $S$ and every injective assignment $I:S\to\{1,\dots,N\}$ of indices to leaves, for almost every iid state vector $s\sim\nu^{\otimes\mathrm{Int}(T)}$,
--   $$
--   \Psi_T\big(v\circ I,\ s\big)=\mathrm{Out}_B\big(T;\ \mathrm{loc}\circ I,\ r\big),\qquad r(w)_e=s(w)_{c(e)}\oplus f(e).
--   $$
--   Here $\mathrm{Out}_B$ is the output of the basic transformation with template $B$ (`rawOut`).
--
--   This is the structural part of the paper, conditional on $\Theta$. Leaves are grouped into leaf, edge and diffuse locations (Proposition 10.7). These locations sit in the relative positions of template leaves and edges (Lemmas 11.1–11.4). Any finite selection of them yields a finite template that reproduces the output (Lemma 11.5, Corollary 11.6).
--
--   **Formalization Note** Hypothesis (H) is the only consequence of the representation used here. All probabilities are with respect to product measures.
-- source:
--   Makarychev, Approximation Algorithms for Satisfiable Phylogenetic CSPs, STOC 2027 submission #1123, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1123.pdf, Sections 10.2-11.2: Lemmas 10.2-10.6, Proposition 10.7, Lemmas 11.1-11.5 and Corollary 11.6, pp.33-40

import Mathlib
import Definitions.hex_25.hex_2d.Def_PhyloCSP_psiRel
import Definitions.hex_80.hex_ec.Def_PhyloCSP_IsTreeRel
import Definitions.hex_ec.hex_b1.Def_PhyloCSP_Pattern

set_option autoImplicit false

open MeasureTheory

namespace PhyloCSP

theorem location_template (α : Measure (ℕ → ℝ × ℕ)) [IsProbabilityMeasure α]
    (ν : Measure (ℕ × ℕ → Bool)) [IsProbabilityMeasure ν]
    (hν : ν.map (fun s i => !s i) = ν)
    (H : ∀ (n : ℕ) (T : Pattern (Fin n)),
      ∀ᵐ us ∂((Measure.pi fun _ : Fin n => α).prod (Measure.pi fun _ : IntNode T.1 => ν)),
        IsTreeRel (fun a b c => decide (psiRel T.1 us.1 us.2 a b c)))
    (N : ℕ) (hN : 1 ≤ N) :
    ∀ᵐ v ∂(Measure.pi fun _ : Fin N => α),
      ∃ (B : Template) (loc : Fin N → B.Loc) (cd : B.Edge → (ℕ × ℕ) × Bool),
        B.n ≤ 2 * N ∧
        ∀ (S : Finset ℕ) (T : Pattern ↥S) (I : ↥S ↪ Fin N),
          ∀ᵐ s ∂(Measure.pi fun _ : IntNode T.1 => ν), ∀ a b c : ↥S,
            psiRel T.1 (fun x => v (I x)) s a b c ↔
              rawOut B T.1 (fun x => loc (I x)) (fun w e => xor (s w (cd e).1) (cd e).2) a b c := by
  sorry

end PhyloCSP
