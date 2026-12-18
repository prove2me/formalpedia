-- Prove2me | Theorems.hex_bd.hex_96.Thm_ConstTimeSurgeryHGP_theorem_1
-- name    : ConstTimeSurgeryHGP.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:20.554566+00:00
-- url     : https://prove2.me/theorems/bd96663b-8b45-5193-ac85-bd80af7dc5ad
-- title:
--   Theorem 1: constant-time surgery on hypergraph product codes (corrected: condition 3 needs rows of $g[i]_0$ of weight $\le1$ or $D_1=0$; space bound with $\max(m_D,n_D)$)
-- statement:
--   Let $C_\bullet=C_1\xrightarrow{\partial_C}C_0$ and $D_\bullet=D_1\xrightarrow{\partial_D}D_0$ be two-term complexes and $(C\otimes D)_\bullet$ the hypergraph product code. Let $c_1,\dots,c_t\in\ker\partial_C$ be linearly independent. For each $i\in[t]$ let $g[i]:G[i]_\bullet\to C_\bullet$ be a three-term gadget satisfying gadget conditions 1-4 for $L=c_i$ (sparsity constant $w$) and the size bound $\dim G[i]_1+\dim G[i]_0+\dim G[i]_{-1}\le s(|c_i|)$ (condition 5 with an explicit size function $s$). Let
--
--   $$
--   A[i]_\bullet=(G[i]\otimes D)_\bullet,\qquad f[i]=g[i]\otimes\mathrm{id}_D:A[i]_\bullet\to(C\otimes D)_\bullet .
--   $$
--
--   Then for every natural $d$ with $d\le d_1((C\otimes D)_\bullet)$ and $d\le d^1((C\otimes D)_\bullet)$:
--
--   1. (fast surgery condition 1) the compacted code $\mathrm{CC}_\bullet=\operatorname{cone}(\sum_if'[i])$ has $d_1(\mathrm{CC}_\bullet)\ge d$ and $d^1(\mathrm{CC}_\bullet)\ge d$;
--   2. (fast surgery condition 2) $d^1(A[i]_\bullet)\ge d$ for every $i$;
--   3. (fast surgery condition 3) for every $i$ such that every row of $g[i]_0$ has weight at most $1$ (or if $D_1=0$), distinct basis vectors of $A[i]_1$ have disjointly supported images under $f[i]_1$;
--   4. (logical action) for every $i$ the map $H_1((C\otimes D)_\bullet)\to H_1(\operatorname{cone}(f[i]))$ induced by the inclusion is surjective with kernel $\{c_i\}\otimes H_0(D_\bullet)=\{[c_i\otimes y]:y\in D_0\}$: the deformed code $\operatorname{cone}(f[i])$ measures exactly the row of $Z$ logical operators $\{c_i\}\otimes H_0(D_\bullet)$;
--   5. (space overhead) for every $i$
--   $$
--   \dim A[i]_0=\dim G[i]_0\dim D_0+\dim G[i]_{-1}\dim D_1\le s(|c_i|)\cdot\max(\dim D_0,\dim D_1).
--   $$
--
--   By the quoted fast surgery result (Lemma 2, Ref. [19]) conditions 1-3 give fault distance $d$ for the protocol of Figure 1 with one round per deformed code, i.e. $O(1)$ time per surgery in amortization; with $s(\ell)=O(\ell\log^3\ell)$ the ancilla count is $\tilde O(n)$. Columns of $Z$ logicals are the same statement for the pair $(D_\bullet,C_\bullet)$, and $X$ logicals the same statement for the transposed complexes $C_0\to C_1$, $D_0\to D_1$.
--
--   **Formalization Note** Conditions 1-4 are hypotheses on the gadgets (`IsMeasurementGadget`); their existence is the quoted Lemma 1 (Refs. [9, 10]) and is not part of this mission. Distances are in $\mathbb N\cup\{\infty\}$.
--
--   Differences from the source:
--   - generalization: "we can construct a sequence of ancillary complexes" from the gadgets of Lemma 1 → for every family of gadgets satisfying conditions 1-4 and the size bound $s$, the lifted complexes have properties 1-5; reason: with gadgets supplied by the quoted Lemma 1 this gives the paper's construction.
--   - correction: fast surgery condition 3 unconditionally → condition 3 for gadgets whose $g[i]_0$ has rows of weight at most $1$, or when $D_1=0$; reason: false without the premise (DISPROOF.md, $K_4$ gadget); excluded cases: exactly the failing ones, gadgets where a check of $C_0$ is hit by two edges of $G[i]_0$ while $D_1\ne0$ (forced whenever a check meets $\operatorname{supp}c_i$ in at least $4$ bits).
--   - reading: "lets us measure rows of $Z$ logical operators" → the inclusion-induced map on $H_1$ is surjective with kernel $\{c_i\}\otimes H_0(D_\bullet)$; reason: this is the content of (44)-(46) and Proposition 1 (p. 12).
--   - reading: "each surgery operation taking $O(1)$ times in amortization", "spacetime overhead $\tilde O(1)$" → fast surgery conditions 1-3 and the space count; reason: the paper derives the time claims from the conditions through the quoted Lemma 2 (Ref. [19], Thm 5.3), which is not part of this paper.
--   - correction: (69) $\dim A[i]_0\le O(|c_i|\log^3|c_i|)\cdot2n_D$ → $\dim A[i]_0\le s(|c_i|)\cdot\max(m_D,n_D)$ with $m_D=\dim D_0$, $n_D=\dim D_1$; reason: (68) gives $\dim G[i]_0m_D+\dim G[i]_{-1}n_D\le(\dim G[i]_0+\dim G[i]_{-1})\max(m_D,n_D)$; the printed factor $2n_D$ follows when $m_D\le2n_D$ and is false in general otherwise (DISPROOF.md: $n_D=1$ and $m_D$ arbitrary make $\dim A[i]_0\ge m_D\dim G[i]_0$ unbounded for a fixed gadget); no case is excluded.
--   - encoding: condition 5's $O(|L|\log^3|L|)$ → an explicit size function $s$; reason: a single instance has no asymptotics; $s(\ell)=K\ell\log^3\ell$ recovers the paper.
--   - encoding: columns and $X$ operators → the same Lean statement applied to $(D,C)$ and to the transposed complexes; reason: $\mathrm{HGP}(D,C)$ is $\mathrm{HGP}(C,D)$ with qubit labels swapped, and the transposed product is the $X/Z$-swapped code.
--   - generalization: $d$ is the distance of the $[[n,k,d]]$ code → any natural $d$ at most both distances; reason: the code distance $\min(d_1,d^1)$ is such a $d$.
-- source:
--   Chang, He, Yoder, Zhu, Jochym-O'Connor, arXiv:2603.02157v1, Theorem 1 (eqs. (68)-(69)), p. 13; construction Section III A (eq. (42)), p. 10; logical action Section III B (eqs. (44)-(46)), pp. 11-12; Lemma 2, p. 8

import Mathlib
import Definitions.hex_b6.hex_85.Def_ConstTimeSurgeryHGP_Gadget

namespace ConstTimeSurgeryHGP

/-- Theorem 1 (arXiv:2603.02157v1, p. 13; corrected): for a hypergraph product code
`(C ⊗ D)•` of two two-term complexes, linearly independent `c_1, …, c_t ∈ ker ∂_C`, and gadgets
`g[i] : G[i]• → C•` satisfying conditions 1-4 (sparsity `w`) and the size bound `s` of
condition 5, the lifted data `A[i]• = (G[i] ⊗ D)•`, `f[i] = g[i] ⊗ id_D` satisfy, for every
natural `d` at most the `Z`- and `X`-distances of `(C ⊗ D)•`:
fast surgery condition 1 (compacted code), condition 2 (meta-check distance), condition 3
whenever every row of `g[i]_0` has weight at most 1 or `D_1 = 0`; each deformed code `cone(f[i])` measures
exactly the row `{c_i} ⊗ H_0(D•)` of `Z` logicals; and
`dim A[i]_0 = dim G[i]_0 dim D_0 + dim G[i]_{-1} dim D_1 ≤ s(|c_i|) max(dim D_0, dim D_1)`. -/
theorem theorem_1 {C D : BasedComplex} (hC : IsTwoTerm C) (hD : IsTwoTerm D) {t : ℕ}
    (c : Fin t → C.Cell → ZMod 2) (hc : ∀ i, C.IsCycle 1 (c i))
    (hli : LinearIndependent (ZMod 2) c) {G : Fin t → BasedComplex}
    (g : ∀ i, ChainMap (G i) C) (w : ℕ) (hg : ∀ i, IsMeasurementGadget (g i) (c i) w)
    (s : ℕ → ℕ) (h5 : ∀ i, GadgetCond5 (G i) (c i) s)
    (d : ℕ) (hd1 : (d : ℕ∞) ≤ (tensor C D).sysDist 1)
    (hd2 : (d : ℕ∞) ≤ (tensor C D).cosysDist 1) :
    FastSurgeryCond1 (fun i => (g i).tensorId D) d ∧
      (∀ i, FastSurgeryCond2 (tensor (G i) D) d) ∧
      (∀ i, (∀ q, C.deg q = 0 →
          (Finset.univ.filter fun e => (G i).deg e = 0 ∧ (g i).mat q e ≠ 0).card ≤ 1) ∨
          (∀ y : D.Cell, D.deg y ≠ 1) →
        FastSurgeryCond3 ((g i).tensorId D)) ∧
      (∀ i, InclHomologySurjective ((g i).tensorId D) 1 ∧
        InclHomologyKernel ((g i).tensorId D) 1
          (fun x => ∃ y : D.Cell → ZMod 2,
            D.IsChain 0 y ∧ (tensor C D).IsBoundary 1 (x + tensorVec (c i) y))) ∧
      (∀ i, (tensor (G i) D).dimAt 0 =
          (G i).dimAt 0 * D.dimAt 0 + (G i).dimAt (-1) * D.dimAt 1 ∧
        (tensor (G i) D).dimAt 0 ≤ s (wt (c i)) * max (D.dimAt 0) (D.dimAt 1)) := by sorry

end ConstTimeSurgeryHGP
