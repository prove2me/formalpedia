-- Prove2me | Theorems.hex_cc.hex_6b.Thm_TCS500_Atlas_TCS7410
-- name    : TCS500.Atlas.TCS7410
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:41.916144+00:00
-- url     : https://prove2.me/theorems/cc6b5f62-5556-5c72-8f30-2e42c0e364f6
-- title:
--   Nondeterminism versus determinism with two two-way heads (TCS-7410)
-- statement:
--   Is there a finite alphabet Sigma and a language L⊆Sigma* recognized by a nondeterministic two-way two-head finite automaton but by no deterministic two-way two-head finite automaton, under the nonsensing model below?
--
--   The input tape is read-only and contains a left endmarker, the finite input, and a right endmarker. A machine has finitely many states and two labelled heads. Initially both heads scan the first input symbol, or the right endmarker for empty input. A transition depends only on the current state and the ordered pair of scanned symbols; it chooses a new state and, for each head, a movement in {−1,0,1}. Heads cannot move outside the endmarkers. There is no extra predicate testing whether the heads occupy the same position: seeing identical symbols does not reveal coincidence.
--
--   A run accepts if it is finite and halts in an accepting state with no enabled transition. A word is accepted by a nondeterministic machine when at least one run accepts. Other runs may reject or continue forever. A deterministic machine has at most one transition per state and scanned-symbol pair; it need not halt on words outside its language. The finite control may be arbitrarily large but is fixed independently of input length. Neither machine has a work tape, counter, stack, advice or extra head. The question compares language classes, not state-size blowups for simulating a specific machine.
--
--   Give a complete Lean-checked language separation, including a nondeterministic recognizer and a proof excluding every deterministic two-head recognizer, or prove equality of these two language classes in Lean. A simulation using more heads or a separation only for one-way input is insufficient.
-- source:
--   TCS-7410, Nondeterminism versus determinism with two two-way heads, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7410. Markus Holzer; Martin Kutrib; Andreas Malcher Multi-Head Finite Automata: Characterizations, Concepts and Open Problems, §2 Definition 1 and subsequent language-class discussion. https://arxiv.org/pdf/0906.3051. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Automata.lean (AtlasA.TCS7410).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS7410 :
    AtlasA.TCS7410 := by sorry
