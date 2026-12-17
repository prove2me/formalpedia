-- Prove2me | Theorems.hex_cd.hex_27.Thm_OptCorrEqEFG_proposition_12
-- name    : OptCorrEqEFG.proposition_12
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:48:45.392975+00:00
-- url     : https://prove2.me/theorems/cd27472b-ae16-56d3-8419-0ea6c1a6e7ff
-- title:
--   Proposition 12 — under perfect recall the conditional distribution on an information set does not depend on the owner's strategy
-- statement:
--   Let $G$ be an extensive-form game with perfect recall, $\tau|_{-i}$ a partial behavioral strategy profile excluding player $i$, $I$ an information set of player $i$ and $v\in I$. For any two behavioral strategies $\alpha,\beta$ of player $i$, $P_{\tau|_{-i}[\alpha]}(v)\cdot P_{\tau|_{-i}[\beta]}(I)=P_{\tau|_{-i}[\beta]}(v)\cdot P_{\tau|_{-i}[\alpha]}(I)$; in particular $P_{\tau|_{-i}[\alpha]}(v\mid I)=P_{\tau|_{-i}[\beta]}(v\mid I)$ whenever both conditional probabilities are defined.
--
--   Differences from the source:
--   - generalization: I reachable under τ|−i; P_{τ|−i[α]}(v | I) = P_{τ|−i[β]}(v | I) → cross-multiplied identity for all behavioral α, β, without the reachability hypothesis; reason: when P_{τ|−i[α]}(I) and P_{τ|−i[β]}(I) are positive (the only case where the source's conditionals are defined) it is the source's equality; when one of them is 0, both sides are 0
--   - encoding: partial profile τ|−i → full profile τ whose i-th component is ignored (the others behavioral); reason: Lean convention; τ|−i[α] is Function.update τ i α
--   - encoding: players 1..n, abstract information sets and action sets → players Fin n, information sets and actions numbered 0, 1, …, the tree on a finite node type with labelled parent edges; reason: Lean convention; every finite game has such a description and renaming changes no instance
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 12, p. 52

import Mathlib
import Definitions.hex_89.hex_18.Def_OptCorrEqEFG_Behavioral

set_option autoImplicit false

namespace OptCorrEqEFG

open EFG

/-- **Proposition 12** (Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 12, p. 52). Let `τ|₋ᵢ` be a partial behavioral strategy
profile excluding player `i` and `I` an information set of player `i` reachable under it. Then for
any two behavioral strategies `α`, `β` of player `i`, `P_{τ|₋ᵢ[α]}(v | I) = P_{τ|₋ᵢ[β]}(v | I)`.

**Formalization Note.** The conditional probabilities are multiplied out:
`P_{τ|₋ᵢ[α]}(v) · P_{τ|₋ᵢ[β]}(I) = P_{τ|₋ᵢ[β]}(v) · P_{τ|₋ᵢ[α]}(I)` for `v ∈ I`. When both
`P_{τ|₋ᵢ[α]}(I)` and `P_{τ|₋ᵢ[β]}(I)` are positive this is the paper's equality; when one of
them is `0` the paper's conditional probability is undefined, and the identity is stated for all
`α`, `β` (so the reachability hypothesis is implied whenever the paper's statement is defined).
`τ|₋ᵢ` is the profile `τ` with its `i`-th component ignored (`Function.update τ i ·`). -/
theorem proposition_12 {V : Type} [Fintype V] [DecidableEq V] (G : EFG V) (hG : G.WellFormed)
    (hPR : G.PerfectRecall) (τ : G.BProf) (i : Fin G.n)
    (hτ : ∀ j, j ≠ i → G.IsBStrat (τ j)) (I : ℕ) (α β : G.BStrat i) (hα : G.IsBStrat α)
    (hβ : G.IsBStrat β) (v : V) (hv : G.InInfo i I v) :
    G.reach (G.bdeviate τ i α) v * G.reachInfo (G.bdeviate τ i β) i I =
      G.reach (G.bdeviate τ i β) v * G.reachInfo (G.bdeviate τ i α) i I := by sorry

end OptCorrEqEFG
