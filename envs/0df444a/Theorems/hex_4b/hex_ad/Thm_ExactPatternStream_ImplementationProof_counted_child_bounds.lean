-- Prove2me | Theorems.hex_4b.hex_ad.Thm_ExactPatternStream_ImplementationProof_counted_child_bounds
-- name    : ExactPatternStream.ImplementationProof.counted_child_bounds
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:56:36.310303+00:00
-- url     : https://prove2.me/theorems/4bada71b-564b-5e63-ac22-87780fc10657
-- title:
--   One logarithmic word width suffices for every live child row
-- statement:
--   For each alphabet exponent $k$ there is a threshold $W$. Take any multiplier $c_w\ge W$, strings of lengths $1\le m\le n\le2m$ with $n\ge3$, an alphabet of size $\sigma\le n^k$ and any hierarchy seed. Write $w=c_w\ell(n)$. At every live height $h$ and level $i<h$, the group metadata and counted slots fit into the prescribed word widths. With $g$ the level’s group size, $s$ its trained payload offset, $D$ its payload length in bits, and $B$ the heap base, the bounds include
--   $$
--   2g<2^w,\qquad s+D<2^w,\qquad B+\lfloor(s+D)/w\rfloor+1<2^w .
--   $$
--   The heap base leaves 512 low words available. When the group uses a projected long key, its projection workspace fits in the two reserved hash segments and every projection cell belongs to the arena charged at height $h$. The same multiplier works for every level and seed.
-- source:
--   Derived word-RAM implementation lemma for Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, §9, Lemma 9.2, p. 29 (PDF p. 30). Accompanying Lean formalization, InProgress/Stage/CountedChildBounds.lean, lines 25–93.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport

theorem ExactPatternStream.ImplementationProof.counted_child_bounds (k : ℕ) : ∃ W : ℕ, ∀ cw≥ W, ∀ {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length),
    1≤ P.length → P.length≤ T.length → T.length≤2*P.length → 3≤ T.length → σ≤ T.length^k →
    let B:=seededBuild P T s
    let w:=cw*ell T.length
    ∀ h≤ topIndex B, ∀ i< h, CountedChildBounds w σ P.length T.length i (promotionHeapBase w σ P.length)
      (trainedPayloadStart σ P.length T.length B i) (lvl B i) (trainedParentArena w σ P.length T.length B h) := by sorry
