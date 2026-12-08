-- Prove2me | Theorems.hex_b6.hex_83.Thm_KurodaLBA_lemma_3
-- name    : KurodaLBA.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:26.513359+00:00
-- url     : https://prove2.me/theorems/b68315ba-05e8-5e38-9cfa-bef833f362f6
-- title:
--   Lemma 3: every order 2 noncontracting grammar has an equivalent linear-bounded grammar
-- statement:
--   For every context-sensitive (noncontracting) grammar $G$ of order 2 over a finite terminal alphabet there is a linear-bounded grammar $G'$ equivalent to $G$: $G'$ is noncontracting, of order 2, length-preserving (Definition 2), every rule $S'\to EF$ of its initial symbol $S'$ has $E=S'$ (Definition 3), and $L(G')=L(G)$.
--
--   Differences from the source:
--   - reading: 'context-sensitive grammar' in Section 1 → Grammar.IsNoncontracting (every rule φ → ψ has |φ| ≤ |ψ|); reason: the convention of p. 210: grammars with |ψ| ≥ |φ| are 'also called context-sensitive' in Section 1
--   - reading: each rule g → ḡ has g = φχψ, ḡ = φωψ with 'a string χ in V_N' (p. 207) → χ is a nonempty string of nonterminals (Grammar.rule_shape); reason: with χ = I a rule could rewrite strings of terminals only, which the definition is meant to exclude; the inventory (def-grammar) reads χ as nonempty; strict context-sensitive rules χ₁Aχ₂ → χ₁ωχ₂ have this shape
-- source:
--   Kuroda, Inform. Control 7 (1964), Lemma 3, p. 211

import Mathlib
import Definitions.hex_af.hex_6e.Def_KurodaLBA_Grammar
import Definitions.hex_15.hex_37.Def_KurodaLBA_Noncontracting
import Definitions.hex_c8.hex_ae.Def_KurodaLBA_Order
import Definitions.hex_de.hex_aa.Def_KurodaLBA_LinearBoundedGrammar

namespace KurodaLBA

/-- Lemma 3 (p. 211), Kuroda, Inform. Control 7 (1964): for every order 2 context-sensitive
(noncontracting) grammar `G` there is a linear-bounded grammar `G'` (Definition 3) equivalent to
`G`. -/
theorem lemma_3 {α : Type} [Fintype α] (G : Grammar α) (hG : G.IsNoncontracting)
    (hord : G.HasOrder 2) :
    ∃ G' : Grammar α, G'.IsLinearBounded ∧ G'.Equivalent G := by sorry

end KurodaLBA
