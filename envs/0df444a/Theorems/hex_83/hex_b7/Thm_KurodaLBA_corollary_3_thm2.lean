-- Prove2me | Theorems.hex_83.hex_b7.Thm_KurodaLBA_corollary_3_thm2
-- name    : KurodaLBA.corollary_3_thm2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:15.574787+00:00
-- url     : https://prove2.me/theorems/83b743bf-4cbe-589f-9976-1d6b6d89846d
-- title:
--   Corollary 3 (to Theorem 2): the complement of a DLBA language is a DLBA language and context-sensitive (corrected: nonempty strings)
-- statement:
--   Let $V_1$ be a finite alphabet and $L\subseteq V_1^*$ be accepted by a deterministic linear-bounded automaton. Then its complement $V_1^*\setminus L$ is accepted by a deterministic linear-bounded automaton, and the nonempty strings of $V_1^*\setminus L$ form a context-sensitive language.
--
--   Differences from the source:
--   - correction: the complement V₁* ∖ L is a context-sensitive language → the nonempty strings of the complement V₁* ∖ L (the complement V₁* ∖ L \ {[]}) form a context-sensitive language; reason: boundary repair at the empty string I: a context-sensitive rule has ω ≠ I (p. 208), so no context-sensitive language contains I (footnote 1, p. 207), while the marker-model automaton of p. 208 runs on every x ∈ V*, including the empty input ##; counterexample to the printed claim: an automaton that moves right in a final state on every symbol accepts (and has computations ending off the right end on) the empty input. Excluded case: only the empty string itself.
--   - encoding: an automaton with vocabulary V ⊇ V₁ accepts L ⊆ V₁* → ∃ finite Γ, injective ι : α → Γ and M over Γ with accepted(M) = {ι(w) | w ∈ L}; reason: the inclusion V₁ ⊆ V is an injection; absolute acceptance (strings over V outside V₁* are not accepted) as defined on p. 209; same instances
--   - reading: 'accepted by a deterministic linear-bounded automaton' (Section 2, where acceptance may be relative to V₁) → absolute acceptance (DLBAAccepts) in hypothesis and conclusion; reason: by the Remark of p. 219 relative and absolute acceptance give the same class, determinism preserved; the absolute form is the stronger conclusion
-- source:
--   Kuroda, Inform. Control 7 (1964), Corollary 3 (to Theorem 2), p. 220

import Mathlib
import Definitions.hex_88.hex_9b.Def_KurodaLBA_IsCSL
import Definitions.hex_b0.hex_d4.Def_KurodaLBA_Acceptance

namespace KurodaLBA

/-- Corollary 3 (to Theorem 2) (p. 220), Kuroda, Inform. Control 7 (1964) (corrected: the
context-sensitive clause is for the nonempty strings): the complement in `V₁*` of a language
accepted by a deterministic linear-bounded automaton is accepted by a deterministic
linear-bounded automaton, and its nonempty strings form a context-sensitive language. -/
theorem corollary_3_thm2 {α : Type} [Fintype α] (L : Language α) (hL : DLBAAccepts L) :
    DLBAAccepts Lᶜ ∧ IsCSL (Lᶜ \ {[]}) := by sorry

end KurodaLBA
