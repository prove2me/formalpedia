-- Prove2me | Theorems.hex_d0.hex_45.Thm_StudentTeacher976_Adaptivity_known_witness_simulation_certificate
-- name    : StudentTeacher976.Adaptivity.known_witness_simulation_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:57:20.117488+00:00
-- url     : https://prove2.me/theorems/d045e4b6-f8c1-5c62-8139-666565c93c4a
-- title:
--   Acceptance certificate for the bounded known-witness simulation
-- statement:
--   Consider Algorithm 1's bounded known-witness simulation for a witness presentation $W$ of a language $L$. Let $f$ be any tuple student, let $q$ be the simulated query count, let $X$ be the input tuple, and let $x$ be the target word. Start at any round $t$ with any existing reply list $Z$ and any witness dictionary. Write $B$ for the remaining simulation budget.
--
--   If the simulation accepts, then some offset $s$ and extension $E$ satisfy
--
--   $$
--   0\le s<B,\qquad |E|=s,
--   $$
--
--   and at simulated round $t+s$, using precisely the old history followed by those $s$ replies, a normalized candidate contains a valid witness for $x$ at its designated coordinate.
--
--   Thus acceptance supplies a checked target witness from a visited round before the budget expires. This assertion needs no student computability, shape, winning, good-pair, dictionary-correctness or positive-input hypothesis. If $B=0$, acceptance is impossible.
--
--   This is the soundness certificate for Algorithm 1's simulated-game acceptance branch, source p.21 lines2–3. Together with the language's witness presentation, it implies that acceptance is impossible for a negative target, independently of the advice's contents.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p21 Algorithm1 lines2–3: simulate each game using known witnesses and accept when a valid target witness is generated. Explicit bounded-execution certificate for that acceptance branch.

import Definitions.hex_09.hex_8b.Def_StudentTeacher976_Adaptivity_KnownWitnessSimulation
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.known_witness_simulation_certificate {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q : ℕ) (X : List Word) (x : Word) (wit : Word → Word)
    (budget t : ℕ) (Z : List TupleReply)
    (h : AdviceRecognizer.recognizes W f q X x wit budget t Z = true) :
    ∃ s, s < budget ∧ ∃ extra : List TupleReply, extra.length = s ∧
      ∃ Y ∈ normalize W f X (t+s) ((Z++extra).map fun z => List.replicate q z),
        ValidWitness W x (Y.getD (X.idxOf x) []) := by sorry
