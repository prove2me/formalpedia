-- Prove2me | Theorems.hex_9e.hex_af.Thm_AHU_Automata_theorem_9_1
-- name    : AHU.Automata.theorem_9_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:54:05.922221+00:00
-- url     : https://prove2.me/theorems/9eaf7c8b-3311-580f-932d-c06719fac3d1
-- title:
--   Theorem 9.1 — every language accepted by an NDFA is a regular set
-- statement:
--   Let $I$ be a finite alphabet and $M=(S,I,\delta,s_0,F)$ an NDFA with finitely many states. Then $L(M)$ is a regular set: there is a regular expression over $I$ denoting $L(M)$.
--
--   Differences from the source:
--   - encoding: regular expressions ∅, ε, a, (p + q), (pq), (p*) and the sets they denote → Mathlib RegularExpression (0, 1, char a, p + q, p * q, star p) with RegularExpression.matches'; reason: the same syntax trees without parenthesis nodes and the same denotation clauses 1-4 of p. 319
--   - encoding: an NDFA with a finite set of states S → an NDFA over a state type S with [Fintype S] (existentially chosen in the conclusion); reason: Lean convention; every finite set of states is such a type
--   - encoding: I ∪ {ε} → Option I (none is ε); reason: Lean convention; same transition functions
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 9.1, p. 321

import Mathlib
import Definitions.hex_b3.hex_d1.Def_AHU_Automata_Regex
import Definitions.hex_15.hex_f7.Def_AHU_Automata_NDFA

namespace AHU.Automata

/-- **Theorem 9.1** (Aho, Hopcroft & Ullman 1974, p. 321): each language accepted by a
nondeterministic finite automaton is a regular set.  The alphabet `I` and the state set `S` are
finite (p. 318, p. 319). -/
theorem theorem_9_1 {I S : Type} [Fintype I] [Fintype S] (M : NDFA I S) :
    IsRegular M.language := by sorry

end AHU.Automata
