-- Prove2me | Theorems.hex_51.hex_cd.Thm_ExactPatternStream_ImplementationProof_counted_kernels_of_groups
-- name    : ExactPatternStream.ImplementationProof.counted_kernels_of_groups
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:35:49.304748+00:00
-- url     : https://prove2.me/theorems/51cd4c9a-6551-571b-907a-ee227ca9f5d0
-- title:
--   Pattern and text row kernels from group calls
-- statement:
--   Let $P,T$ be the pattern and text, with lengths $1\le m\le n\le 2m$, $n\ge 3$, over an alphabet of size $\sigma\le n^k$. The machine uses words of $w=c_w\ell(n)$ bits.
--
--   Assume the shared physical group routine processes each indexed child that can be visited in the pattern and text phases. There are then two fixed row-entry functions and a width threshold such that each reachable pattern child is evaluated and each text-row visit has its prescribed action. The same normalized procedure can be used for both entries.
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission, §9, Lemma 9.2, p. 29 (PDF p. 30). Derived implementation lemma in Stage.CountedGroupImplementation, declaration counted_kernels_of_groups.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof SeedRow OnlineReport MeasureTheory MainProof

theorem ExactPatternStream.ImplementationProof.counted_kernels_of_groups (groups : CountedPhysicalGroups) : CountedKernelRealization := by sorry
