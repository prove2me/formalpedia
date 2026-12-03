-- Prove2me | Theorems.hex_5e.hex_b6.Thm_ExactPatternStream_ImplementationProof_canonical_chunks
-- name    : ExactPatternStream.ImplementationProof.canonical_chunks
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:47:30.400672+00:00
-- url     : https://prove2.me/theorems/5eb66369-4c30-5fa1-b1c7-bff4ae72ca2d
-- title:
--   The streaming parent evaluator agrees with the parse-tree hash
-- statement:
--   Fix a pattern $P$ of length $m\ge1$, a text $T$ of length $m\le n\le2m$, and one vector of level seeds. At a nonterminal level $j$, take a complete padded group $X$ from either the pattern or the text. The evaluator reads the level seed for the group key length and returns exactly the parent label prescribed by the seeded parsing rule, including its hash, its counter and its annotation.
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, section 9, Lemma 9.2, pp. 27–29 (PDF pp. 28–30). Derived implementation result in Stage.OnlineParentCorrect, declaration canonical_chunks.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open SoundProof CompletenessProof

theorem ExactPatternStream.ImplementationProof.canonical_chunks {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (j : ℕ) (hj : j< topIndex (seededBuild P T ω)) :
    let L:=lvl (seededBuild P T ω) j
    let keyLen:=L.g*levelBits σ P.length L.i
    let ev:=canonicalParent σ P.length L.i L.c T.length L.u L.v
    ∀ (S : List ParseTree) (A : List Bool), ((S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT)) →
      ∀ X ∈ chunks id (pad (labels S) A L.u L.c L.v (.marker L.i)).1 L.g,
        ev.run (levelSeed ω L.i keyLen) X=seededF ω L.i L.u L.v L.c X := by sorry
