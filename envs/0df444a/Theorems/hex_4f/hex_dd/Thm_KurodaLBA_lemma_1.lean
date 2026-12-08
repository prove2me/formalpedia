-- Prove2me | Theorems.hex_4f.hex_dd.Thm_KurodaLBA_lemma_1
-- name    : KurodaLBA.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:38.912692+00:00
-- url     : https://prove2.me/theorems/4fdd4c07-ec4b-52b8-b165-e1a26c8d1e93
-- title:
--   Lemma 1: an order n noncontracting grammar (n ≥ 3) has an equivalent order n − 1 one
-- statement:
--   For every $n\ge 3$ and every context-sensitive (noncontracting) grammar $G$ of order $n$ over a finite terminal alphabet, there is a context-sensitive (noncontracting) grammar $G'$ of order $n-1$ equivalent to $G$, i.e. $L(G')=L(G)$.
--
--   Differences from the source:
--   - reading: 'context-sensitive grammar' in Section 1 → Grammar.IsNoncontracting (every rule φ → ψ has |φ| ≤ |ψ|); reason: the convention of p. 210: grammars with |ψ| ≥ |φ| are 'also called context-sensitive' in Section 1
--   - reading: each rule g → ḡ has g = φχψ, ḡ = φωψ with 'a string χ in V_N' (p. 207) → χ is a nonempty string of nonterminals (Grammar.rule_shape); reason: with χ = I a rule could rewrite strings of terminals only, which the definition is meant to exclude; the inventory (def-grammar) reads χ as nonempty; strict context-sensitive rules χ₁Aχ₂ → χ₁ωχ₂ have this shape
-- source:
--   Kuroda, Inform. Control 7 (1964), Lemma 1, p. 210

import Mathlib
import Definitions.hex_af.hex_6e.Def_KurodaLBA_Grammar
import Definitions.hex_15.hex_37.Def_KurodaLBA_Noncontracting
import Definitions.hex_c8.hex_ae.Def_KurodaLBA_Order

namespace KurodaLBA

/-- Lemma 1 (p. 210), Kuroda, Inform. Control 7 (1964): for every `n ≥ 3`, every order `n`
context-sensitive (noncontracting) grammar `G` has an equivalent order `n − 1` context-sensitive
(noncontracting) grammar `G'`. -/
theorem lemma_1 {α : Type} [Fintype α] (n : ℕ) (hn : 3 ≤ n) (G : Grammar α)
    (hG : G.IsNoncontracting) (hord : G.HasOrder n) :
    ∃ G' : Grammar α, G'.IsNoncontracting ∧ G'.HasOrder (n - 1) ∧ G'.Equivalent G := by sorry

end KurodaLBA
