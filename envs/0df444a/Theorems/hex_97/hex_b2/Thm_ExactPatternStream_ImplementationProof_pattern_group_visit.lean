-- Prove2me | Theorems.hex_97.hex_b2.Thm_ExactPatternStream_ImplementationProof_pattern_group_visit
-- name    : ExactPatternStream.ImplementationProof.pattern_group_visit
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:47:19.543819+00:00
-- url     : https://prove2.me/theorems/97b2c39e-d874-5456-aae8-dc8f21e40fa0
-- title:
--   Child ordinal and packed state at a pattern-row visit
-- statement:
--   Let $1\le |P|\le |T|\le2|P|$. Suppose the public pattern state is reading its flat-stage bank after $j$ symbols, and the next raw symbol reaches a row with a child. Its index lies strictly below the current top, and the top lies in the seeded hierarchy. The child is exactly the indexed pattern-tree label, the stage is the corresponding ordinal lane, and the packed row meanings before and after this visit represent consecutive child ordinals.
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission, §9, Lemma 9.2, p. 29 (PDF p. 30). Derived implementation lemma in Stage.PatternGroupOrdinal, declaration pattern_group_visit.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport GroupReader Dispatch

theorem ExactPatternStream.ImplementationProof.pattern_group_visit {σ p w : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (a : ZMod p)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (j : ℕ) (hj : j< P.length) (fs rows top)
    (prior : publicPatternState P T s a j=.reading fs rows top)
    (ls : PatternBank LaneMemory) (f : FlatStage LeafItem LaneMemory) (rest : PatternBank LaneMemory) (x : Label) (tot : ℕ)
    (vis : TextVisit ((2^w-1)/2) fs (.raw P[j].val) ls (f::rest) (some x) tot) :
    let B:=seededBuild P T s
    let i:=ls.length
    let L:=lvl B i
    let ord:=patternChildOrdinal P L fs i j
    let base:=promotionHeapBase w σ P.length
    let start:=trainedPayloadStart σ P.length T.length B i
    i< top.index ∧ top.index≤ topIndex B ∧ ∃ hv : ord< L.P.length,
      x=L.P[ord].label ∧ f=ordinalLane s T.length L L.P L.AP ord ∧
      (∀ g,countedPatternMeaning P T s a w j i g=ordinalPayload s w T.length base start L L.P L.AP ord) ∧
      (∀ g,countedPatternMeaning P T s a w (j+1) i g=ordinalPayload s w T.length base start L L.P L.AP (ord+1)) := by sorry
