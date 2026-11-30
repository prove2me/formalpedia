-- Prove2me | Theorems.hex_b1.hex_c7.Thm_SPGT_S13_lemma_12_5
-- name    : SPGT.S13.lemma_12_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:58:05.916735+00:00
-- url     : https://prove2.me/theorems/b1c79079-176e-589b-abe3-53cd41116b4b
-- title:
--   CRST 12.5: antipaths of diagonal vertices end at stars
-- statement:
--   Let $G$ be a Berge graph with no appearance of $K_4$, no even prism, no 1-breaker and no 2-breaker, and let $K=((A,C,B),a_0\text{-}R_0\text{-}b_0)$ be a strongly maximal staircase in $G$. Let $q_1\text{-}\cdots\text{-}q_k$ be an antipath such that $q_2,\dots,q_{k-1}$ are both left- and right-diagonal, $q_1$ is left-diagonal and not right-diagonal, and $q_k$ is right-diagonal and not left-diagonal. Then $q_1$ is a left-star and $q_k$ is a right-star.
--
--   Here $v\notin V(K)$ is left-diagonal if it is complete to $A\cup\{b_0\}$, and right-diagonal if it is complete to $B\cup\{a_0\}$. The lemma is used in the proofs of 13.1 and 13.2.
--
--   **Formalization Note.** Strips, steps, banisters, staircases, stars, vertex types and breakers are the mission-VI definitions `StrongPerfectGraph.OddPrism.*`; paths are induced paths listed as Lean lists, and an antipath is an induced path of the complement.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, Section 12, 12.5, p. 142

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

theorem lemma_12_5 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G) (h2 : ¬ HasTwoBreaker G)
    (A C B : Set V) (r : List V) (a₀ b₀ : V)
    (hK : IsStronglyMaximalStaircase G A C B r)
    (ha₀ : r.head? = some a₀) (hb₀ : r.getLast? = some b₀)
    (qs : List V) (hq : IsInducedPath Gᶜ qs) (q₁ qₖ : V)
    (hq₁ : qs.head? = some q₁) (hqₖ : qs.getLast? = some qₖ)
    (hmid : ∀ (i : ℕ) (x : V), 0 < i → i + 1 < qs.length → qs[i]? = some x →
      IsLeftDiagonal G A C B r b₀ x ∧ IsRightDiagonal G A C B r a₀ x)
    (hfirst : IsLeftDiagonal G A C B r b₀ q₁ ∧ ¬ IsRightDiagonal G A C B r a₀ q₁)
    (hlast : IsRightDiagonal G A C B r a₀ qₖ ∧ ¬ IsLeftDiagonal G A C B r b₀ qₖ) :
    IsLeftStar G A C B q₁ ∧ IsRightStar G A C B qₖ := by sorry

end SPGT.S13
