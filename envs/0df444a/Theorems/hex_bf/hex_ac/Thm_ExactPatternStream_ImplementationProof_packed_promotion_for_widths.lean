-- Prove2me | Theorems.hex_bf.hex_ac.Thm_ExactPatternStream_ImplementationProof_packed_promotion_for_widths
-- name    : ExactPatternStream.ImplementationProof.packed_promotion_for_widths
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:35:51.893239+00:00
-- url     : https://prove2.me/theorems/bfac3f36-0a49-526b-b885-aba198da22e5
-- title:
--   Space-bounded packed promotion at every sufficiently large width
-- statement:
--   Let $P,T$ be the pattern and text, with lengths $1\le m\le n\le 2m$, $n\ge 3$, over an alphabet of size $\sigma\le n^k$. The machine uses words of $w=c_w\ell(n)$ bits.
--
--   There is a threshold $W\ge 2048(k+1)$. For every $c_w\ge W$ there is a constant $K$ such that a positive nonterminal pattern-level promotion, started from a ready packed state, returns the next level's head and the required heap representation on every tape. It preserves input, output, coin position and the protected source words. At every intermediate clock the write history is contained in the next trained arena and space is at most $$
--   B_K(n)=K\log_2 n\log_2\log_2 n.
--   $$
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission, §9, Lemma 9.2, p. 29 (PDF p. 30). Derived implementation lemma in Stage.PromotionFromLock, declaration packed_promotion_for_widths.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

theorem ExactPatternStream.ImplementationProof.packed_promotion_for_widths (k : ℕ) :
    ∃ W : ℕ, 2048*(k+1)≤ W ∧ ∀ cw, W≤ cw → ∃ K, PackedPromotionAt k cw K := by sorry
