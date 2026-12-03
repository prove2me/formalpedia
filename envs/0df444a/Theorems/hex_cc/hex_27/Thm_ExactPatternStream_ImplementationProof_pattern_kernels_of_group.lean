-- Prove2me | Theorems.hex_cc.hex_27.Thm_ExactPatternStream_ImplementationProof_pattern_kernels_of_group
-- name    : ExactPatternStream.ImplementationProof.pattern_kernels_of_group
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:47:19.51462+00:00
-- url     : https://prove2.me/theorems/cc277023-70fa-5f51-953c-851bbcb8f9a3
-- title:
--   Pattern-row kernels from physically placed group calls
-- statement:
--   Let $P,T$ have lengths $1\le m\le n\le 2m$, and fix the seeds and one coin tape. Suppose the word width is at least $5\ell(n)$, the counted-row instructions are present at the required addresses, and the grouped-child routine implements every call reached by the pattern. Then the physically placed pattern sweep realizes its child-kernel contract with the packed row contents prescribed by the abstract pattern state.
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission, §9, Lemma 9.2, p. 29 (PDF p. 30). Derived implementation lemma in Stage.PatternGroupVisit, declaration pattern_kernels_of_group.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport GroupReader Dispatch

theorem ExactPatternStream.ImplementationProof.pattern_kernels_of_group {σ p w : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (a : ZMod p)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (wide : 5*ell T.length≤ w) (Q : Program) (ω : Tape w) (body : ℕ→Program)
    (sites : PatternWordSites Q (countedGroupRow body)) (kernel : PatternGroupsAt P T s a Q ω body) :
    PatternChildKernels P T s a ω Q (countedGroupRow body) (countedPatternMeaning P T s a w) := by sorry
