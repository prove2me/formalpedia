-- Prove2me | Theorems.hex_c9.hex_f0.Thm_ExactPatternStream_ImplementationProof_pattern_last_dispatch
-- name    : ExactPatternStream.ImplementationProof.pattern_last_dispatch
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:35:49.269363+00:00
-- url     : https://prove2.me/theorems/c9f07406-735c-5870-abda-1a0aeee7917b
-- title:
--   Charged-space bound at the pattern-to-text dispatch
-- statement:
--   Let $P,T$ be the pattern and text, with lengths $1\le m\le n\le 2m$, $n\ge 3$, over an alphabet of size $\sigma\le n^k$. The machine uses words of $w=c_w\ell(n)$ bits.
--
--   Suppose the machine has consumed the last pattern character, reached the four-instruction dispatch with countdown one, and its learned payload and write history satisfy the final-pattern invariant. For every sufficiently large width it reaches a completed first text-read state with empty input and output, preserves the coin cursor, and prepares the learned text rows. Throughout the final feed, including clocks after the read has blocked, the written cells stay in the trained arena and space is at most $$
--   B_K(n)=K\log_2 n\log_2\log_2 n.
--   $$
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission, §9, Lemma 9.2, p. 29 (PDF p. 30). Derived implementation lemma in Stage.PatternLastDispatch, declaration pattern_last_dispatch.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof SeedRow OnlineReport CompletenessProof

theorem ExactPatternStream.ImplementationProof.pattern_last_dispatch (k : ℕ) : ∃ W : ℕ,∀ cw,W≤ cw → ∃ K : ℕ,
    ∀ {σ p dispatch again phasePC readPC : ℕ} [NeZero p] {Q : Program}
    (P T : List (Fin σ)) (seed : Seeds σ P.length) (a : ZMod p) (hm : 1≤ P.length),
    P.length≤ T.length → T.length≤2*P.length → 3≤ T.length → σ≤ T.length^k →
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let B:=seededBuild P T seed
    let arena:=trainedParentArena w σ m n B (topIndex B)
    (∀ i<4,Q[dispatch+i]?=(patternPhaseCode again phasePC)[i]?) → TextPhaseAt Q phasePC readPC → Q[readPC]?=some (.read 28) →
    ∀ (ω : Tape w) (j : ℕ) (last : j+1=m) (prev c : Config w) (payload : ℕ→List Bool) (initial : ℕ→ℕ),
    streamState Q P T ω j=some prev → Reach Q ω (feed prev [(streamWords P T).getD j 0]) c →
    c.pc=dispatch → c.input=[] → c.output=[] → (c.mem 172).toNat=1 → c.written⊆arena →
    PatternLastData P T seed a c payload initial → ∃ z,streamState Q P T ω m=some z ∧ z.pc=readPC ∧
      z.input=[] ∧ z.output=[] ∧ z.coinPos=c.coinPos ∧ TextPhaseReady P T seed a payload z ∧ z.written⊆arena ∧
      ∀ s,(run Q ω (feed prev [(streamWords P T).getD j 0]) s).written⊆arena ∧
        (spaceBits w (run Q ω (feed prev [(streamWords P T).getD j 0]) s):ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by sorry
