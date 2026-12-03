-- Prove2me | Theorems.hex_62.hex_0c.Thm_ExactPatternStream_ImplementationProof_first_public_record_at_least
-- name    : ExactPatternStream.ImplementationProof.first_public_record_at_least
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:35:51.6678+00:00
-- url     : https://prove2.me/theorems/620c643f-41da-59d4-ab88-e1f011eb31e7
-- title:
--   First packed record at the first unequal pattern symbol
-- statement:
--   Let $P,T$ be the pattern and text, with lengths $1\le m\le n\le 2m$, $n\ge 3$, over an alphabet of size $\sigma\le n^k$. The machine uses words of $w=c_w\ell(n)$ bits.
--
--   For any prescribed minimum width multiplier, there are a larger-or-equal multiplier and a uniform charge constant. The fixed public input program uses a uniform joint seed draw. Almost surely, at a nonconstant pattern's first unequal symbol it builds the packed first record, retains the coin position prescribed by its sampler and returns with the corresponding initial storage and bounded write history.
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission, §9, Lemma 9.2, p. 29 (PDF p. 30). Derived implementation lemma in Stage.FirstPublicRecordComplete, declaration first_public_record_at_least.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

theorem ExactPatternStream.ImplementationProof.first_public_record_at_least (k minWidth : ℕ) :
    ∃ cw K : ℕ, minWidth ≤ cw ∧ FirstPublicRecordAt k cw K := by sorry
