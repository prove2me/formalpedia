-- Prove2me | Theorems.hex_4d.hex_58.Thm_ExactPatternStream_ImplementationProof_sweep_short_absorb_site
-- name    : ExactPatternStream.ImplementationProof.sweep_short_absorb_site
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:35:49.310148+00:00
-- url     : https://prove2.me/theorems/4d5805c5-a62e-5537-8e91-64dafbc4d549
-- title:
--   A placed short-key callback advances exactly one slot
-- statement:
--   Let $P$ and $T$ have lengths $1\le m\le n\le2m$ with $n\ge3$, over an alphabet of size $\sigma\le n^k$. Fix the hierarchy seed and a word width $w\ge2(64(k+1)+33)\ell(n)$, where $\ell$ is the integer logarithmic length used by the implementation. At a nonfinal level take the expanded child at position $p$ of either parse. Suppose its group has size $g$, its key fits the short width, the stored trace has the correct child labels and counter values, and the caller supplies the valid packed child. The heap and address bounds hold and the charged set contains the required marker workspace. At a placement $e$ of the absorb routine the run satisfies
--
--   $$
--   \operatorname{pc}(z)=e+375,\qquad \operatorname{slot}(z)=(p\bmod g)+1.
--   $$
--
--   The slot formula denotes the updated packed short-row state and its valid calling arguments. Registers 150 and 152 retain their entry values, and the row, registers and stream state satisfy the specified frame. The caller can keep its padding counters live across the callback.
-- source:
--   Derived word-RAM implementation lemma for P. Gawrychowski, W. Janczewski, C. Jin and J. Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, §9, Lemma 9.2, p. 29 (PDF p. 30). The instruction addresses and register conventions are specific to the accompanying Lean formalization, InProgress/Stage/SweepPassShortPaths.lean, lines 66–88, sweep_short_absorb_site.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof CounterProof PackedRAM HashProof SoundProof CompletenessProof

theorem ExactPatternStream.ImplementationProof.sweep_short_absorb_site {σ w exponent : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^exponent) (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed)) (Q : Program) (ω : ℕ→BitVec w)
    (base start entry : ℕ) (site : GroupSite Q entry sweepShortAbsorb) (safe : 456≤ base)
    (L : Level) (lev : L=lvl (seededBuild P T seed) j)
    (S : List ParseTree) (A : List Bool) (side : (S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT))
    (idx p : ℕ) (valid : p<(payload S A L.i L.w L.u L.c L.v).length) (g : ShortGroupTrace w σ P.length T.length L)
    (div : p/(L.c+2)=idx) (kids : g.children=counterChildLabels L S A idx) (vals : g.values=payloadCounterInputs σ P.length L S A idx)
    (mode : (L.c+2)*levelBits σ P.length L.i≤ hashB σ P.length)
    (cursor : g.foot start<2^w) (cap : base+g.foot start/w+1<2^w) (area : Finset ℕ) (charge : shortMarkerArena g base start⊆area)
    (a : Config w) (pc : a.pc=entry) (ready : g.Ready base start (p%(L.c+2)) a)
    (val : a.mem 37=packedLabelWord w σ P.length L.i (streamChildLabel (payload S A L.i L.w L.u L.c L.v) p valid)) :
    ∃ d,Reach Q ω a d ∧ d.pc=entry+375 ∧ g.Ready base start (p%(L.c+2)+1) d ∧
      d.mem 150=a.mem 150 ∧ d.mem 152=a.mem 152 ∧ GroupLaneEffect base start (g.foot start+5) area a d := by sorry
