-- Prove2me | Theorems.hex_9c.hex_05.Thm_ExactPatternStream_ImplementationProof_placed_long_group_child
-- name    : ExactPatternStream.ImplementationProof.placed_long_group_child
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:36:07.064429+00:00
-- url     : https://prove2.me/theorems/9c056fc4-54f7-5a3a-887a-c92a1ff79013
-- title:
--   The relocated long-key branch returns the correct row and parent
-- statement:
--   Let $P$ and $T$ have lengths $1\le m\le n\le2m$ with $n\ge3$, over an alphabet of size $\sigma\le n^k$. Fix the hierarchy seed and a word width $w\ge2(64(k+1)+33)\ell(n)$, where $\ell$ is the integer logarithmic length used by the implementation. Consider a level $i<h$ with the selected height $h$ no greater than the final hierarchy height. At a valid child of either parse, assume the placed group program, arena bounds and long-key row represent the corresponding cursor and child. If the group’s encoded key exceeds the hash width, its long branch returns to the common accumulator at
--
--   $$
--   \operatorname{pc}(z)=e+8490,\qquad z[21]=\text{child padding},\qquad z[22]=\mathbf1_{\{\text{a parent is kept}\}}.
--   $$
--
--   Here $e$ is the group entry address. The row represents the next ordinal, and a kept parent is returned with its packed label and activity bit. The run respects the charged arena and preserves the required caller state. The same branch applies at a partial pattern height and at the full text height.
-- source:
--   Derived word-RAM implementation lemma for P. Gawrychowski, W. Janczewski, C. Jin and J. Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, §9, Lemma 9.2, p. 29 (PDF p. 30). The instruction addresses and register conventions are specific to the accompanying Lean formalization, InProgress/Stage/LongPhysicalKernel.lean, lines 10–74, placed_long_group_child.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof GroupReader OnlineReport

theorem ExactPatternStream.ImplementationProof.placed_long_group_child {σ w exponent i h entry : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length) (hn : 3≤ T.length)
    (alpha : σ≤ T.length^exponent) (wide : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (hi : i< h) (live : h≤ topIndex (seededBuild P T seed)) (Q : Program) (ω : Tape w)
    (sites : PatternNormalizedAt Q entry physicalShortRow physicalLongRow) :
    let B:=seededBuild P T seed
    let L:=lvl B i
    let D:=lvl B (i+1)
    let base:=promotionHeapBase w σ P.length
    let start:=trainedPayloadStart σ P.length T.length B i
    let arena:=trainedParentArena w σ P.length T.length B h
    CountedChildBounds w σ P.length T.length i base start L arena →
    ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
    ((S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T)) →
    ∀ (k : ℕ) (valid : k< S.length) (done spare : Bool),
    let x:=S[k].label
    let pos:=countedOrdinal L S A k
    let cur:=countedCursor L S A k
    let xs:=counterChildLabels L S A (pos/L.g)
    let group : LongGroupTrace w σ P.length T.length L:=packedLongTrace seed L xs cur.1 cur.2 done spare
    hashB σ P.length<(L.c+2)*levelBits σ P.length L.i →
    ∀ a : Config w,a.pc=normalizedLongEntry entry physicalShortRow → group.Ready base start (pos%L.g) a →
      a.mem 37=packedLabelWord w σ P.length L.i x →
      PlacedGroupReturn seed Q ω T.length base i start (entry+8490) L S A parents k valid arena a := by sorry
