-- Prove2me | Theorems.hex_73.hex_f6.Thm_SPGT_S13_lemma_11_2
-- name    : SPGT.S13.lemma_11_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:57:29.488213+00:00
-- url     : https://prove2.me/theorems/73f658f0-45ed-4edb-bf1a-dc8dbad839d4
-- title:
--   CRST 11.2: a vertex joined to both banister ends is $B$-complete or a left-star
-- statement:
--   Let $G$ be a Berge graph with no appearance of $K_4$. Let $S=(A,C,B)$ be a step-connected strip in $G$ and let $a_0\text{-}R_0\text{-}b_0$ be a banister. Let $v\in V(G)\setminus V(S)$ have a neighbour in $V(S)$ and be nonadjacent to $b_0$. Let $P$ be a path in $G\setminus(V(S)\cup\{a_0\})$ from $v$ to $b_0$, and let $Q$ be a path in $G\setminus(V(S)\cup\{b_0\})$ from $v$ to $a_0$, such that there are no edges from $P^*\cup Q^*$ to $V(S)$. Then either $v$ is $B$-complete, or $v$ is a left-star.
--
--   It is used in 11.5 and 12.1 to classify vertices adjacent to the strip that can reach both ends of a banister.
--
--   **Formalization Note.** Strips, steps, banisters, staircases, stars, vertex types and breakers are the mission-VI definitions `StrongPerfectGraph.OddPrism.*`; paths are induced paths listed as Lean lists, and an antipath is an induced path of the complement.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, Section 11, 11.2, p. 129

import Mathlib
import Definitions.hex_b4.hex_b4.Def_StrongPerfectGraph_OddPrism_IsBerge
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn
import Definitions.hex_56.hex_c2.Def_StrongPerfectGraph_OddPrism_IsPrism
import Definitions.hex_e0.hex_b4.Def_StrongPerfectGraph_OddPrism_IsStaircase
import Definitions.hex_5c.hex_73.Def_StrongPerfectGraph_OddPrism_StaircaseVertexTypes
import Definitions.hex_e3.hex_0a.Def_StrongPerfectGraph_OddPrism_IsOneBreaker
import Definitions.hex_ff.hex_19.Def_StrongPerfectGraph_OddPrism_IsTwoBreaker

namespace SPGT.S13

open StrongPerfectGraph.OddPrism

theorem lemma_11_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (A C B : Set V) (hS : IsStepConnected G A C B)
    (r₀ : List V) (hr₀ : IsBanister G A C B r₀) (a₀ b₀ : V)
    (ha₀ : r₀.head? = some a₀) (hb₀ : r₀.getLast? = some b₀)
    (v : V) (hv : v ∉ A ∪ B ∪ C) (hvS : ∃ x ∈ A ∪ B ∪ C, G.Adj v x) (hvb₀ : ¬ G.Adj v b₀)
    (P : List V) (hP : IsInducedPath G P) (hPv : P.head? = some v) (hPb : P.getLast? = some b₀)
    (hPout : ∀ x ∈ P, x ∉ A ∪ B ∪ C ∧ x ≠ a₀)
    (hPint : ∀ x ∈ P, x ≠ v → x ≠ b₀ → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s)
    (Q : List V) (hQ : IsInducedPath G Q) (hQv : Q.head? = some v) (hQa : Q.getLast? = some a₀)
    (hQout : ∀ x ∈ Q, x ∉ A ∪ B ∪ C ∧ x ≠ b₀)
    (hQint : ∀ x ∈ Q, x ≠ v → x ≠ a₀ → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s) :
    (∀ b ∈ B, G.Adj v b) ∨ IsLeftStar G A C B v := by sorry

end SPGT.S13
