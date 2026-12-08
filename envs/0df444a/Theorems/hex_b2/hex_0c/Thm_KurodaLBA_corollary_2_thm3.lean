-- Prove2me | Theorems.hex_b2.hex_0c.Thm_KurodaLBA_corollary_2_thm3
-- name    : KurodaLBA.corollary_2_thm3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:39.992699+00:00
-- url     : https://prove2.me/theorems/b20cb5b9-ccea-5569-ae37-af79172193b3
-- title:
--   Corollary 2 (to Theorem 3): languages of nondeterministic pushdown automata are accepted by deterministic linear-bounded automata
-- statement:
--   For every finite input alphabet $V_1$ and every nondeterministic pushdown automaton $P$ over $V_1$ (finite states and stack alphabet, $\varepsilon$-moves allowed, acceptance by final state), the language accepted by $P$ is accepted by a deterministic linear-bounded automaton.
--
--   Differences from the source:
--   - reading: 'Nondeterministic pushdown storage automata can be simulated by deterministic linear-bounded automata' → for every PDA P, DLBAAccepts P.language; reason: the paper defines neither the pushdown storage automaton (it cites Chomsky 1962) nor 'simulated'; it derives the corollary from Theorem 3 and Theorem 0.2 (languages accepted by such automata are context-free), so 'simulated' means 'accepts the same language'
--   - reading: nondeterministic pushdown storage automaton (undefined in the paper) → KurodaLBA.PDA: one-way, finite states and stack alphabet, finitely many moves per triple, ε-moves, acceptance by final state; reason: the standard model; acceptance by empty stack gives the same class of languages. The PDA's language may contain I; the statement is for its full language
--   - encoding: an automaton with vocabulary V ⊇ V₁ accepts L ⊆ V₁* → ∃ finite Γ, injective ι : α → Γ and M over Γ with accepted(M) = {ι(w) | w ∈ L}; reason: the inclusion V₁ ⊆ V is an injection; absolute acceptance (strings over V outside V₁* are not accepted) as defined on p. 209; same instances
-- source:
--   Kuroda, Inform. Control 7 (1964), Corollary 2 (to Theorem 3), p. 222

import Mathlib
import Definitions.hex_b0.hex_d4.Def_KurodaLBA_Acceptance
import Definitions.hex_cf.hex_56.Def_KurodaLBA_PDA

namespace KurodaLBA

/-- Corollary 2 (to Theorem 3) (p. 222), Kuroda, Inform. Control 7 (1964): nondeterministic
pushdown storage automata can be simulated by deterministic linear-bounded automata — the
language accepted by any nondeterministic pushdown automaton is accepted by a deterministic
linear-bounded automaton. -/
theorem corollary_2_thm3 {α : Type} [Fintype α] (P : PDA α) :
    DLBAAccepts P.language := by sorry

end KurodaLBA
