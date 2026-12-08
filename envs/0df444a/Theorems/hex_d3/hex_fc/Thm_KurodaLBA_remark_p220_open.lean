-- Prove2me | Theorems.hex_d3.hex_fc.Thm_KurodaLBA_remark_p220_open
-- name    : KurodaLBA.remark_p220_open
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:27.005481+00:00
-- url     : https://prove2.me/theorems/d3fcc8d7-b074-5e47-9cdd-eae34642ab60
-- title:
--   Remark (Section 2, p. 220): if LBAs are no more powerful than DLBAs, context-sensitive languages are closed under complement (corrected: complement in V₁⁺)
-- statement:
--   Suppose that every language (over any finite alphabet) accepted by a linear-bounded automaton is accepted by a deterministic linear-bounded automaton. Then for every finite alphabet $V_1$: for every context-sensitive $L\subseteq V_1^*$, the complement $V_1^+\setminus L$ in the set $V_1^+=V_1^*\setminus\{I\}$ of nonempty strings is context-sensitive; and the context-sensitive languages over $V_1$ form a Boolean algebra of subsets of $V_1^+$: $\emptyset$ and $V_1^+$ are context-sensitive, and context-sensitive languages are closed under intersection and union (and, as just said, complement in $V_1^+$).
--
--   Differences from the source:
--   - correction: the class 𝔏₁ of context-sensitive languages is closed under complementation, and hence is a Boolean algebra → closed under complement in V₁⁺ = V₁* ∖ {I}; a Boolean algebra of subsets of V₁⁺; reason: boundary repair at the empty string: no context-sensitive language contains I (ω ≠ I, p. 208), so the complement in V₁* of a context-sensitive language always contains I and is never context-sensitive; complementation is taken in V₁⁺. Excluded case: the empty string only
--   - reading: 'nondeterministic linear-bounded automata are not essentially more powerful than deterministic linear-bounded automata' → ∀ finite β, ∀ L ⊆ β*, LBAAccepts L → DLBAAccepts L; reason: 'not essentially more powerful' = every language accepted by an automaton is accepted by a deterministic one, for every alphabet
--   - reading: 'the class of languages' (a single class) → one class of subsets of V₁* for each finite alphabet V₁ (α : Type, [Fintype α]); reason: complement is taken 'in V₁*' (p. 219), so the Boolean algebra is one of subsets of V₁* for a fixed V₁
-- source:
--   Kuroda, Inform. Control 7 (1964), Remark (Section 2, p. 220): determinism and complementation of context-sensitive languages, p. 220

import Mathlib
import Definitions.hex_88.hex_9b.Def_KurodaLBA_IsCSL
import Definitions.hex_b0.hex_d4.Def_KurodaLBA_Acceptance

namespace KurodaLBA

/-- Remark (Section 2, p. 220), Kuroda, Inform. Control 7 (1964) — determinism and
complementation (corrected: complement in `V₁⁺`): if every language accepted by a linear-bounded
automaton is accepted by a deterministic one, then for every finite alphabet `V₁` the
context-sensitive languages over `V₁` are closed under complementation in `V₁⁺ = V₁* ∖ {I}` and
form a Boolean algebra of subsets of `V₁⁺` (they contain `∅` and `V₁⁺` and are closed under
intersection and union). -/
theorem remark_p220_open
    (hdet : ∀ (β : Type) [Fintype β] (L : Language β), LBAAccepts L → DLBAAccepts L)
    (α : Type) [Fintype α] :
    (∀ L : Language α, IsCSL L → IsCSL (({w | w ≠ []} : Language α) \ L)) ∧
      IsCSL (⊥ : Language α) ∧ IsCSL ({w | w ≠ []} : Language α) ∧
      (∀ L₁ L₂ : Language α, IsCSL L₁ → IsCSL L₂ → IsCSL (L₁ ⊓ L₂)) ∧
      (∀ L₁ L₂ : Language α, IsCSL L₁ → IsCSL L₂ → IsCSL (L₁ ⊔ L₂)) := by sorry

end KurodaLBA
