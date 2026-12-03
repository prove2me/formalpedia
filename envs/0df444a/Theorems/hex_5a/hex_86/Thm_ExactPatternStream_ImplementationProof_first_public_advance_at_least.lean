-- Prove2me | Theorems.hex_5a.hex_86.Thm_ExactPatternStream_ImplementationProof_first_public_advance_at_least
-- name    : ExactPatternStream.ImplementationProof.first_public_advance_at_least
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:48:46.607157+00:00
-- url     : https://prove2.me/theorems/5a865d3e-5c08-5e40-bee6-8388ed94cca2
-- title:
--   The first pattern promotion branches to the next read or the trained phase
-- statement:
--   For any polynomial alphabet exponent $k$ and requested minimum word multiplier $C$, choose $c_w\ge C$ and a constant $K$. For inputs of lengths $1\le m\le n\le2m$ with $n\ge3$ and alphabet size at most $n^k$, the canonical random-tape draw has the uniform joint law of hierarchy seeds and a residual field element. Almost surely, if the pattern is nonconstant and its first change is at zero-based position $j$, consuming that symbol installs the first promotion record and reaches
--   $$
--   \operatorname{pc}=\begin{cases}
--   \text{trained entry},&j+1=m,\\
--   \text{next pattern entry},&j+1<m.
--   \end{cases}
--   $$
--
--   The state contains the correct level-one head, top control and sampler cursor, and has empty input and output buffers. From feeding this symbol to the return, the space used at every clock is at most $K\log_2 n\log_2\log_2 n$. The program may be followed by arbitrary code.
-- source:
--   Derived word-RAM implementation lemma for Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, §9, Lemma 9.2, p. 29 (PDF p. 30). Accompanying Lean formalization, InProgress/Stage/FirstPublicAdvance.lean, lines 67–149.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

theorem ExactPatternStream.ImplementationProof.first_public_advance_at_least (k minWidth : ℕ) :
    ∃ cw K : ℕ,minWidth≤ cw ∧ FirstPublicAdvanceAt k cw K := by sorry
