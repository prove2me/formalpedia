-- Prove2me | Theorems.hex_b0.hex_a7.Thm_KurodaLBA_lemma_4
-- name    : KurodaLBA.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:42.514899+00:00
-- url     : https://prove2.me/theorems/b0a74adc-cd8b-5f6c-8da2-6c7c4f0c5868
-- title:
--   Lemma 4: the language of a linear-bounded grammar is accepted by a linear-bounded automaton
-- statement:
--   For every linear-bounded grammar $G$ (Definition 3) over a finite terminal alphabet $V_T$ there is a (possibly nondeterministic) linear-bounded automaton which accepts $L(G)$: for some finite vocabulary $V\supseteq V_T$, the automaton accepts exactly the strings of $L(G)$ (strings over $V$ that are not in $L(G)$, in particular those not over $V_T$, are not accepted).
--
--   Differences from the source:
--   - reading: 'context-sensitive grammar' in Section 1 → Grammar.IsNoncontracting (every rule φ → ψ has |φ| ≤ |ψ|); reason: the convention of p. 210: grammars with |ψ| ≥ |φ| are 'also called context-sensitive' in Section 1
--   - reading: each rule g → ḡ has g = φχψ, ḡ = φωψ with 'a string χ in V_N' (p. 207) → χ is a nonempty string of nonterminals (Grammar.rule_shape); reason: with χ = I a rule could rewrite strings of terminals only, which the definition is meant to exclude; the inventory (def-grammar) reads χ as nonempty; strict context-sensitive rules χ₁Aχ₂ → χ₁ωχ₂ have this shape
--   - encoding: an automaton with vocabulary V ⊇ V₁ accepts L ⊆ V₁* → ∃ finite Γ, injective ι : α → Γ and M over Γ with accepted(M) = {ι(w) | w ∈ L}; reason: the inclusion V₁ ⊆ V is an injection; absolute acceptance (strings over V outside V₁* are not accepted) as defined on p. 209; same instances
--   - reading: multivalued behavior function μ (p. 209); deterministic = Myhill's function μ : V′ × Σ → V′ × Σ × {−1, 0, 1} (p. 208) → μ a s is a nonempty set of moves; deterministic means μ a s is a singleton; reason: a multivalued function is defined at every argument (Myhill's deterministic μ is total); a computation therefore ends only by leaving the tape, as on p. 209
--   - encoding: boundary symbol # ∉ V, V′ = V ∪ {#}, tape #x#, moves k ∈ {−1, 0, 1} → Option Γ with none = #, tape none :: map some x ++ [none], Dir with toInt ∈ {−1, 0, 1}; leaving the tape = moving to position −1 or |x| + 2; reason: Lean convention; same machines and computations
-- source:
--   Kuroda, Inform. Control 7 (1964), Lemma 4, p. 212

import Mathlib
import Definitions.hex_af.hex_6e.Def_KurodaLBA_Grammar
import Definitions.hex_de.hex_aa.Def_KurodaLBA_LinearBoundedGrammar
import Definitions.hex_1d.hex_43.Def_KurodaLBA_LBA
import Definitions.hex_b0.hex_d4.Def_KurodaLBA_Acceptance

namespace KurodaLBA

/-- Lemma 4 (p. 212), Kuroda, Inform. Control 7 (1964): for every linear-bounded grammar `G`
there is a (nondeterministic) linear-bounded automaton which accepts the language `L(G)`: over
some finite tape vocabulary `Γ ⊇ α` it accepts exactly the strings of `L(G)`. -/
theorem lemma_4 {α : Type} [Fintype α] (G : Grammar α) (hG : G.IsLinearBounded) :
    LBAAccepts G.language := by sorry

end KurodaLBA
