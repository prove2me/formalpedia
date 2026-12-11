-- Prove2me | Theorems.hex_9c.hex_9f.Thm_AHU_Automata_theorem_9_3
-- name    : AHU.Automata.theorem_9_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:54:12.616845+00:00
-- url     : https://prove2.me/theorems/9c9fd38f-2d8c-541e-9c85-279a1cb40c6e
-- title:
--   Theorem 9.3 — every regular set is accepted by a DFA
-- statement:
--   Let $I$ be a finite alphabet. If $L\subseteq I^*$ is a regular set, then $L$ is accepted by a DFA: an NDFA with finitely many states, $\delta(s,\epsilon)=\emptyset$ and $\|\delta(s,a)\|\le 1$ for all states $s$ and $a\in I$.
--
--   Differences from the source:
--   - encoding: regular expressions ∅, ε, a, (p + q), (pq), (p*) and the sets they denote → Mathlib RegularExpression (0, 1, char a, p + q, p * q, star p) with RegularExpression.matches'; reason: the same syntax trees without parenthesis nodes and the same denotation clauses 1-4 of p. 319
--   - encoding: an NDFA with a finite set of states S → an NDFA over a state type S with [Fintype S] (existentially chosen in the conclusion); reason: Lean convention; every finite set of states is such a type
--   - encoding: I ∪ {ε} → Option I (none is ε); reason: Lean convention; same transition functions
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 9.3, p. 324

import Mathlib
import Definitions.hex_b3.hex_d1.Def_AHU_Automata_Regex
import Definitions.hex_15.hex_f7.Def_AHU_Automata_NDFA

namespace AHU.Automata

/-- **Theorem 9.3** (Aho, Hopcroft & Ullman 1974, p. 324): if `L` is a regular set over a finite
alphabet `I`, then `L` is accepted by a DFA (an NDFA with finitely many states, no `ε`-moves and
at most one move on each state and symbol). -/
theorem theorem_9_3 {I : Type} [Fintype I] (L : Language I) (hL : IsRegular L) :
    ∃ (S : Type) (_ : Fintype S) (M : NDFA I S), M.IsDFA ∧ M.language = L := by sorry

end AHU.Automata
