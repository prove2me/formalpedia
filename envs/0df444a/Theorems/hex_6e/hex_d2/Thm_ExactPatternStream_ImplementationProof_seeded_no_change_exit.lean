-- Prove2me | Theorems.hex_6e.hex_d2.Thm_ExactPatternStream_ImplementationProof_seeded_no_change_exit
-- name    : ExactPatternStream.ImplementationProof.seeded_no_change_exit
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:47:49.672155+00:00
-- url     : https://prove2.me/theorems/6ed2a81b-eb6f-5d25-a17f-8df943e9feed
-- title:
--   A homogeneous pattern exits training with its exact run count
-- statement:
--   Suppose the pattern is nonempty and every symbol equals its head. Whenever the residual sampler succeeds, feeding the last pattern symbol reaches the no-change exit on that same tape. The program stores the decoded head, the full pattern length, the text countdown and the alphabet size. Input and output are empty, the coin cursor still points just past the accepted draw, and all writes during this feed have addresses below 512.
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, §9, Lemma 9.2, p. 29 (PDF p. 30). Derived implementation lemma seeded_no_change_exit in InProgress/Stage/AlternateNoChangeExit.lean, line 12.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport SeedRow

theorem ExactPatternStream.ImplementationProof.seeded_no_change_exit {σ w : ℕ} (k : ℕ) (P T : List (Fin σ)) (post : Program)
    (bank cache paused promote finish : ℕ) (low : 174≤ bank) (cacheHigh : bank+18≤ cache)
    (pausedHigh : cache+3≤ paused) (reserved : paused+18≤512)
    (hm : 1≤ P.length) (lengths : P.length≤ T.length) (small : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^k)
    (wide : (8*(64*(k+2)+2))*ell T.length≤ w) (ω : Tape w) :
    let p : ℕ:=residualPrime T.length P.length σ
    letI : NeZero p:=⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    let Q:=seededCountingProgram bank cache paused promote finish post
    let head:=P[0]'hm
    let j:=P.length-1
    P=List.replicate P.length head →
    ∀ (a : ZMod p) (used : ℕ) (rf : p≤2^w),TapeDraw.readWord (fieldWord p w rf) ω=some (a,used) →
    ∃ c t,streamState Q P T ω j=some c ∧
      let f:=feed c [(streamWords P T).getD j 0]
      let z:=run Q ω f t
      z.pc=finish ∧ z.input=[] ∧ z.output=[] ∧ z.coinPos=used ∧
      z.mem 1=BitVec.ofNat w head.val ∧ z.mem 2=BitVec.ofNat w P.length ∧ z.mem 8=1 ∧
      z.mem 32=BitVec.ofNat w (P.length-1) ∧ (z.mem 171).toNat=σ ∧
      ∀ u≤ t,(run Q ω f u).written⊆Finset.range 512 := by sorry
