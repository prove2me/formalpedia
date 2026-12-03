-- Prove2me | Theorems.hex_6c.hex_88.Thm_ExactPatternStream_ImplementationProof_first_public_digest_at_least
-- name    : ExactPatternStream.ImplementationProof.first_public_digest_at_least
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:36:02.515791+00:00
-- url     : https://prove2.me/theorems/6c887343-9405-509d-ad8e-2f6826f6c88c
-- title:
--   First parent digest on the public input stream
-- statement:
--   Let $P,T$ be the pattern and text, with lengths $1\le m\le n\le 2m$, $n\ge 3$, over an alphabet of size $\sigma\le n^k$. The machine uses words of $w=c_w\ell(n)$ bits.
--
--   Given any minimum multiplier, choose a word multiplier at least that large and a space constant. The joint seed draw has uniform law. For almost every tape and every nonconstant pattern, feeding the first unequal symbol reaches the digest return with the first parent of the seeded parse represented in the designated hash word. The first-record storage and sampler cursor remain valid and every clock through this calculation has space at most $$
--   B_K(n)=K\log_2 n\log_2\log_2 n.
--   $$
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission, §9, Lemma 9.2, p. 29 (PDF p. 30). Derived implementation lemma in Stage.FirstPublicDigest, declaration first_public_digest_at_least.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

theorem ExactPatternStream.ImplementationProof.first_public_digest_at_least (k minWidth : ℕ) :
    ∃ cw K : ℕ, minWidth≤ cw ∧ FirstPublicDigestAt k cw K := by sorry
