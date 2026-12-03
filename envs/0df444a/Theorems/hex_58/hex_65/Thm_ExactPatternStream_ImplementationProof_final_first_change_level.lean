-- Prove2me | Theorems.hex_58.hex_65.Thm_ExactPatternStream_ImplementationProof_final_first_change_level
-- name    : ExactPatternStream.ImplementationProof.final_first_change_level
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:47:56.841655+00:00
-- url     : https://prove2.me/theorems/58659674-76a6-5389-8db6-08767544919c
-- title:
--   A last-symbol first change gives a one-level pattern hierarchy
-- statement:
--   Let a nonconstant pattern $P$ and text $T$ have lengths $1\le m\le n\le 2m$. Assume the first symbol of $P$ different from $P[0]$ occurs at index $m-1$. For every hierarchy seed $s$, the seeded build $B$ satisfies
--   $$
--   \operatorname{topIndex}(B)=1,\qquad \operatorname{patternTail}(B_1)=[\,].
--   $$
--   Thus the first promotion consumes all available pattern events.
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, §9, Lemma 9.2, p. 29 (PDF p. 30). Derived implementation lemma in InProgress/Stage/FirstLastTraining.lean, lines 36–59, final_first_change_level.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

theorem ExactPatternStream.ImplementationProof.final_first_change_level {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (nonconstant : P≠List.replicate P.length (P[0]'hm))
    (last : P.findIdx (fun a=> decide (a≠P[0]'hm))+1=P.length) :
    let B:=seededBuild P T seed
    topIndex B=1 ∧ patternTail (lvl B 1)=[] := by sorry
