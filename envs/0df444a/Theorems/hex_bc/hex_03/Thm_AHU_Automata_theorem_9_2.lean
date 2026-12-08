-- Prove2me | Theorems.hex_bc.hex_03.Thm_AHU_Automata_theorem_9_2
-- name    : AHU.Automata.theorem_9_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:54:08.110346+00:00
-- url     : https://prove2.me/theorems/bc03f6da-0603-5f25-b026-15b123fdc852
-- title:
--   Theorem 9.2 — every regular expression α has an NDFA with one final state, at most 2|α| states and at most two moves out of each state
-- statement:
--   Let $I$ be a finite alphabet and $\alpha$ a regular expression over $I$. Then there exists an NDFA $M=(S,I,\delta,s_0,\{s_f\})$ with exactly one final state $s_f$ accepting the language denoted by $\alpha$ such that
--   1. $\|S\|\le 2|\alpha|$, where $|\alpha|$ is the number of symbols of $\alpha$ not counting parentheses;
--   2. for each $a\in I\cup\{\epsilon\}$, $\delta(s_f,a)$ is empty;
--   3. for each $s\in S$, $\sum_{a\in I\cup\{\epsilon\}}\|\delta(s,a)\|\le 2$.
--
--   Differences from the source:
--   - generalization: |α| = number of symbols in the string α, parentheses included (footnote, p. 322) → AHU.Automata.length α, which counts no parentheses (∅, ε, letters, + and * one symbol each; concatenation none); reason: length α is at most the length of every written form of α, so ‖S‖ ≤ 2·length α implies the book's bound; the footnote on p. 322 states this strengthening and the book's proof (cases (a)–(d)) gives it
--   - encoding: regular expressions ∅, ε, a, (p + q), (pq), (p*) and the sets they denote → Mathlib RegularExpression (0, 1, char a, p + q, p * q, star p) with RegularExpression.matches'; reason: the same syntax trees without parenthesis nodes and the same denotation clauses 1-4 of p. 319
--   - encoding: an NDFA with a finite set of states S → an NDFA over a state type S with [Fintype S] (existentially chosen in the conclusion); reason: Lean convention; every finite set of states is such a type
--   - encoding: I ∪ {ε} → Option I (none is ε); reason: Lean convention; same transition functions
--   - encoding: ‖δ(s, a)‖ → Set.encard (δ s a), summed in ℕ∞ over a : Option I; reason: Lean convention; equals the number of elements for the finite sets involved
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 9.2, p. 322

import Mathlib
import Definitions.hex_b3.hex_d1.Def_AHU_Automata_Regex
import Definitions.hex_15.hex_f7.Def_AHU_Automata_NDFA

namespace AHU.Automata

/-- **Theorem 9.2** (Aho, Hopcroft & Ullman 1974, p. 322): for every regular expression `α` over a
finite alphabet `I` there is an NDFA `M = (S, I, δ, s₀, {s_f})` accepting the language denoted by
`α` such that
1. `‖S‖ ≤ 2|α|`;
2. `δ(s_f, a) = ∅` for each `a ∈ I ∪ {ε}`;
3. for each `s ∈ S`, the sum of `‖δ(s, a)‖` over all `a ∈ I ∪ {ε}` is at most `2`.
Here `|α|` is `AHU.Automata.length α`, the number of symbols of `α` not counting parentheses. -/
theorem theorem_9_2 {I : Type} [Fintype I] (α : RegularExpression I) :
    ∃ (S : Type) (_ : Fintype S) (M : NDFA I S) (s_f : S),
      M.F = {s_f} ∧ M.language = α.matches' ∧
      Fintype.card S ≤ 2 * length α ∧
      (∀ a : Option I, M.δ s_f a = ∅) ∧
      ∀ s : S, ∑ a : Option I, (M.δ s a).encard ≤ 2 := by sorry

end AHU.Automata
