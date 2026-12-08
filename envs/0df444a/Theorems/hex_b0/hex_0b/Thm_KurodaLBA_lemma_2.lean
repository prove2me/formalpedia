-- Prove2me | Theorems.hex_b0.hex_0b.Thm_KurodaLBA_lemma_2
-- name    : KurodaLBA.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:43.564168+00:00
-- url     : https://prove2.me/theorems/b00bdf12-1602-5f88-b6db-5d550672e60d
-- title:
--   Lemma 2: every noncontracting grammar is equivalent to a noncontracting grammar of order 2
-- statement:
--   Every context-sensitive (noncontracting) grammar $G$ over a finite terminal alphabet is equivalent to a context-sensitive (noncontracting) grammar $G'$ of order 2: $L(G')=L(G)$ and both sides of every rule of $G'$ have length at most 2.
--
--   Differences from the source:
--   - reading: 'context-sensitive grammar' in Section 1 → Grammar.IsNoncontracting (every rule φ → ψ has |φ| ≤ |ψ|); reason: the convention of p. 210: grammars with |ψ| ≥ |φ| are 'also called context-sensitive' in Section 1
--   - reading: each rule g → ḡ has g = φχψ, ḡ = φωψ with 'a string χ in V_N' (p. 207) → χ is a nonempty string of nonterminals (Grammar.rule_shape); reason: with χ = I a rule could rewrite strings of terminals only, which the definition is meant to exclude; the inventory (def-grammar) reads χ as nonempty; strict context-sensitive rules χ₁Aχ₂ → χ₁ωχ₂ have this shape
--   - reading: 'equivalent to an order 2 grammar' → equivalent to a noncontracting grammar of order 2; reason: Definition 1 defines order only for context-sensitive (Section 1 sense) grammars, Lemma 2 is obtained by iterating Lemma 1, whose output is context-sensitive, and Lemma 3 consumes it as an order 2 context-sensitive grammar
-- source:
--   Kuroda, Inform. Control 7 (1964), Lemma 2, p. 211

import Mathlib
import Definitions.hex_af.hex_6e.Def_KurodaLBA_Grammar
import Definitions.hex_15.hex_37.Def_KurodaLBA_Noncontracting
import Definitions.hex_c8.hex_ae.Def_KurodaLBA_Order

namespace KurodaLBA

/-- Lemma 2 (p. 211), Kuroda, Inform. Control 7 (1964): every context-sensitive (noncontracting)
grammar is equivalent to an order 2 context-sensitive (noncontracting) grammar. -/
theorem lemma_2 {α : Type} [Fintype α] (G : Grammar α) (hG : G.IsNoncontracting) :
    ∃ G' : Grammar α, G'.IsNoncontracting ∧ G'.HasOrder 2 ∧ G'.Equivalent G := by sorry

end KurodaLBA
