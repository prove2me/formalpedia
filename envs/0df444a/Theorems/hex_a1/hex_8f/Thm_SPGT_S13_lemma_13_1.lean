-- Prove2me | Theorems.hex_a1.hex_8f.Thm_SPGT_S13_lemma_13_1
-- name    : SPGT.S13.lemma_13_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:02:47.344044+00:00
-- url     : https://prove2.me/theorems/a18fb8cf-d917-50cf-bff0-f5bbb5a4438b
-- title:
--   CRST 13.1: trajectories of optimal banisters
-- statement:
--   Let $G$ be a Berge graph with no appearance of $K_4$, no even prism, no 1-breaker and no 2-breaker. Let $K=((A,C,B),a_0\text{-}R_0\text{-}b_0)$ be a strongly maximal staircase in $G$ and let $x_1,\dots,x_t$ be a right-sequence. Let $b$ be a right-star, let $a\text{-}R\text{-}b$ be a $b$-optimal banister, and let $a\text{-}w_1\text{-}\cdots\text{-}w_n$ be the trajectory of $a$, with $W=\{w_1,\dots,w_n\}$. Then $n$ is odd, and either
--
--   1. $b$ is the unique vertex of $R$ that is $W$-complete, or
--   2. $R$ has length $1$, and there is an even $m$ with $1\le m<n$ such that $a\text{-}w_1\text{-}\cdots\text{-}w_m\text{-}b$ is an antipath.
--
--   This is the technical core of the treatment of 3-breakers; it is used to prove 13.2.
--
--   **Formalization Note.** Right-sequences, trajectories and optimal banisters are the definitions in `SPGT_OddPrism`; the trajectory of $a$ is stored as the list $[w_1,\dots,w_n]$.  Strips, steps, banisters, staircases, stars, vertex types and breakers are the mission-VI definitions `StrongPerfectGraph.OddPrism.*`; paths are induced paths listed as Lean lists, and an antipath is an induced path of the complement.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, Section 13, 13.1, p. 145

import Mathlib
import Definitions.hex_b4.hex_b4.Def_StrongPerfectGraph_OddPrism_IsBerge
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn
import Definitions.hex_56.hex_c2.Def_StrongPerfectGraph_OddPrism_IsPrism
import Definitions.hex_e0.hex_b4.Def_StrongPerfectGraph_OddPrism_IsStaircase
import Definitions.hex_5c.hex_73.Def_StrongPerfectGraph_OddPrism_StaircaseVertexTypes
import Definitions.hex_e3.hex_0a.Def_StrongPerfectGraph_OddPrism_IsOneBreaker
import Definitions.hex_ff.hex_19.Def_StrongPerfectGraph_OddPrism_IsTwoBreaker
import Definitions.hex_75.hex_84.Def_SPGT_OddPrism

namespace SPGT.S13

open StrongPerfectGraph.OddPrism

theorem lemma_13_1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G) (h2 : ¬ HasTwoBreaker G)
    (A C B : Set V) (r₀ : List V) (hK : IsStronglyMaximalStaircase G A C B r₀)
    (xs : List V) (hxs : SPGT.IsRightSequence G A C B xs)
    (b : V) (hb : IsRightStar G A C B b) (R : List V)
    (hR : SPGT.IsOptimalBanister G A C B xs b R)
    (a : V) (ha : R.head? = some a) (ws : List V) (hws : SPGT.IsTrajectory G A xs a ws) :
    Odd ws.length ∧
      ((∀ x ∈ R, (∀ w ∈ ws, G.Adj x w) ↔ x = b) ∨
        (R.length = 2 ∧ ∃ m : ℕ, Even m ∧ 1 ≤ m ∧ m < ws.length ∧
          IsInducedPath Gᶜ (a :: ws.take m ++ [b]))) := by sorry

end SPGT.S13
