-- Prove2me | Theorems.hex_d8.hex_d1.Thm_ExactPatternStream_ImplementationProof_counted_group_open_bounds
-- name    : ExactPatternStream.ImplementationProof.counted_group_open_bounds
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:56:36.525747+00:00
-- url     : https://prove2.me/theorems/d8d144ab-7cc4-5553-95b5-ffd9101e8e6b
-- title:
--   Uniform workspace bounds for opening every learned group
-- statement:
--   For each fixed polynomial alphabet exponent $k$ there is a multiplier threshold $W$. With $1\le m\le n\le2m$, $n\ge3$, $\sigma\le n^k$ and $w=c_w\ell(n)$ for $c_w\ge W$, fix any hierarchy seed. Every group below a live height $h$ has the register widths, addresses and charged storage required by the row-opening subroutine. If $L$ is the group’s encoded key length, $b$ its hash width, and $r$ the root bit offset in the row, then among these bounds are
--   $$
--   2(L+b+4)<2^w,\qquad b\le w,\qquad r<2^w,\qquad B+\lfloor r/w\rfloor+1<2^w,
--   $$
--   where $B$ is the heap base. The charged arena contains the prescribed opening cells, with the additional projection requirements in the long-key case. These bounds permit the same opener in the pattern and text scans.
-- source:
--   Derived word-RAM implementation lemma for Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, §9, Lemma 9.2, p. 29 (PDF p. 30). Accompanying Lean formalization, InProgress/Stage/CountedGroupOpenBounds.lean, lines 9–73.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport

theorem ExactPatternStream.ImplementationProof.counted_group_open_bounds (k : ℕ) : ∃ W : ℕ, ∀ cw≥ W, ∀ {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length),
    1≤ P.length → P.length≤ T.length → T.length≤2*P.length → 3≤ T.length → σ≤ T.length^k →
    let B:=seededBuild P T s
    let w:=cw*ell T.length
    ∀ h≤ topIndex B, ∀ i< h, GroupOpenBounds w σ P.length T.length (promotionHeapBase w σ P.length)
      (trainedPayloadStart σ P.length T.length B i) (lvl B i) (trainedParentArena w σ P.length T.length B h) := by sorry
