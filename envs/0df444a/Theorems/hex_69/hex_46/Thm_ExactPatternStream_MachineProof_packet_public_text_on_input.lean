-- Prove2me | Theorems.hex_69.hex_46.Thm_ExactPatternStream_MachineProof_packet_public_text_on_input
-- name    : ExactPatternStream.MachineProof.packet_public_text_on_input
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:45:54.79136+00:00
-- url     : https://prove2.me/theorems/69463cb3-c35e-5728-95c1-3111f307fd97
-- title:
--   A per-character packet routine realizes every text deadline
-- statement:
--   Let $P,T$ have lengths $1\le m\le n\le2m$. Fix a word width $w$, tape, hierarchy seed, modulus $p\ne0$ and residual evaluation point. Assume the clock, residue arithmetic, alphabet and learned reporter fields fit in a word. Start at the trained, silent public read with its initialized rows and reporter. Suppose the lower-lane instruction block realizes the packet transition on each successive text character and preserves the stated row interpretation outside the reporter registers. For every $i\le n$, the run completes the prefix ending after $i$ text characters and reports
--   $$
--   \max(0,i+1-m)
--   $$
--   bits. Each bit equals the packet matcher at its deadline, and the final output list equals the seeded matcher's answers. The coin position stays fixed. The write history at every feed is contained in the initial write history, the specified working arena and registers numbered $0$ through $35$.
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, §9, Lemma 9.2, p. 29 (PDF p. 30). Derived implementation lemma in InProgress/Stage/TextPassOnInput.lean, lines 50–156, packet_public_text_on_input.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport Dispatch

theorem ExactPatternStream.MachineProof.packet_public_text_on_input {w σ p : ℕ} [NeZero p] (pre body post : Program)
    (P T : List (Fin σ)) (seed : Seeds σ P.length) (a : ZMod p) (ω : ℕ→BitVec w)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length) (clockFit : 4*P.length<2^w) (square : p*p≤2^w) (residue : σ< p)
    (arena : Finset ℕ) (terminal : BitVec w)
    (rowsAt : ℕ → List (FlatStage LeafItem LaneMemory) → (ℕ→BitVec w) → Prop)
    (frame : ∀ i fs mem mem', rowsAt i fs mem → (∀ j, 36 ≤ j → mem' j=mem j) → rowsAt i fs mem') :
    let left:=pre++textLeafInputCode++body
    let Q:=left++packetFinishCode left.length++(reporterEmitCode (packetEnd left.length) pre.length++post)
    let pat:=learnPattern seed a T.length (rawEvents P)
    let initial:=bareInit pat.residual pat.symbol (triggerStart pat.count (decide (pat.layers.length=0)))
    let rows:=compileLayers seed T.length pat.layers
    pat.count+1<2^w → 2*pat.residual.1<2^w →
    (∀ i : ℕ, ∀ hi : i< T.length,
      let st:=(T.take i).foldl (packetTextTick a pat.residual pat.symbol) (rows,initial)
      let raw:=bareStep a pat.residual pat.symbol st.2 (.leaf (.one (.sym T[i].val)))
      PacketLaneStep Q ω (pre.length+textLeafInputCode.length) left.length
        a pat.residual pat.symbol terminal arena (rowsAt i) (rowsAt (i+1)) T[i] st.1 raw) →
    ∀ z : Config w, streamState Q P T ω P.length=some z → z.pc=pre.length →
      z.output=[] → (z.mem 32).toNat=2*P.length-1-P.length →
      z.mem 1=terminal → z.mem 2=z.mem 1 → rowsAt 0 rows z.mem →
      ReporterMemory a pat.residual pat.symbol initial z.mem →
    ∀ i≤ T.length, ∃ d, streamState Q P T ω (P.length+i)=some d ∧
      d.output.length=i+1-P.length ∧
      (∀ j < i+1-P.length,d.output[j]?=some
        (packetTextBit seed a T.length pat (T.take (P.length+j))).toNat) ∧
      (i=T.length → d.output=answersOf P T (seededMatch P T (seed,a))) ∧
      d.coinPos=z.coinPos ∧ d.written⊆z.written∪(arena∪Finset.range 36) ∧
      (i< T.length → ∀ t, (run Q ω (feed d [(streamWords P T).getD (P.length+i) 0]) t).written
        ⊆z.written∪(arena∪Finset.range 36)) := by sorry
