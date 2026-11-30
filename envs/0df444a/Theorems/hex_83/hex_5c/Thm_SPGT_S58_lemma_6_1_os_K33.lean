-- Prove2me | Theorems.hex_83.hex_5c.Thm_SPGT_S58_lemma_6_1_os_K33
-- name    : SPGT.S58.lemma_6_1_os_K33
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:37:51.94059+00:00
-- url     : https://prove2.me/theorems/835c6c97-1e9a-5318-bbf1-20d06e1b7de3
-- title:
--   CRST 6.1 claim (12), $K_{3,3}$ case: overshadowed appearance of $K_{3,3}$ in $\overline G$
-- statement:
--   Let $G$ be a graph with complement $\overline G$, and let $Q=q_1\cdots q_m$ be an antipath of $G$ (an induced path of $\overline G$) with $m\ge 3$ vertices, $m$ odd. Call a vertex outside $Q$ of type $X_1$ if it is adjacent in $G$ to $q_2,\dots,q_m$ but not to $q_1$, of type $X_2$ if it is adjacent to $q_1,\dots,q_{m-1}$ but not to $q_m$, and of type $X$ if it is adjacent to every vertex of $Q$.
--
--   Let $\varepsilon_{ij}$ ($i,j\in\{0,1,2\}$) be nine distinct vertices such that $\varepsilon_{ij}$ and $\varepsilon_{kl}$ are adjacent in $G$ exactly when they share a row or a column:
--
--   $$\varepsilon_{ij}\sim_G\varepsilon_{kl}\iff (i=k\ \text{or}\ j=l)\ \text{and}\ (i,j)\ne(k,l).$$
--
--   In other words, they induce $L(K_{3,3})$. Suppose $\varepsilon_{00},\varepsilon_{11}$ have type $X_1$, $\varepsilon_{01},\varepsilon_{10}$ have type $X_2$, and $\varepsilon_{02},\varepsilon_{12},\varepsilon_{20},\varepsilon_{21}$ have type $X$; there is no condition on $\varepsilon_{22}$. Then for every graph $J$ isomorphic to $K_{3,3}$ there is an **overshadowed appearance of $J$ in $\overline G$**.
--
--   This is the configuration reached in claim (12) of the proof of 6.1 when $H=K_{3,3}$, with sides $\{b,v,u\}$ and $\{b_1,b_2,b_3\}$ and $\varepsilon$ indexing the edges. In $\overline G$, the vertices $\varepsilon_{ij}$ other than $\varepsilon_{22}$, together with $Q$ as a long branch, form the line graph of a subdivision of $K_{3,3}$, and $\varepsilon_{22}$ overshadows it. The conclusion is the second outcome of 6.1.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, Section 6, proof of 6.1, claim (12), p. 91

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lemma_6_1_os_K33 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : SimpleGraph W) (hJ : IsK33Graph J)
    (Q : List V) (hQ : IsInducedPath Gᶜ Q) (hQ3 : 3 ≤ Q.length) (hodd : Odd Q.length)
    (ε : Fin 3 → Fin 3 → V) (hinj : ∀ i j k l, ε i j = ε k l → i = k ∧ j = l)
    (hadj : ∀ i j k l, G.Adj (ε i j) (ε k l) ↔ (i = k ∨ j = l) ∧ ¬ (i = k ∧ j = l))
    (hX₁ : ∀ x ∈ [ε 0 0, ε 1 1], x ∉ Q ∧ (∀ y ∈ Q.tail, G.Adj x y) ∧ ∀ y ∈ Q.head?, ¬ G.Adj x y)
    (hX₂ : ∀ x ∈ [ε 0 1, ε 1 0], x ∉ Q ∧ (∀ y ∈ Q.dropLast, G.Adj x y) ∧ ∀ y ∈ Q.getLast?, ¬ G.Adj x y)
    (hX : ∀ x ∈ [ε 0 2, ε 1 2, ε 2 0, ε 2 1], x ∉ Q ∧ ∀ y ∈ Q, G.Adj x y) :
    ∃ R' : W → W → List V, IsAppearance J Gᶜ R' ∧ IsOvershadowed J Gᶜ R' := by sorry

end SPGT.S58
