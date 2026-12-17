-- Prove2me | Theorems.hex_cb.hex_a6.Thm_OptCorrEqEFG_proposition_1
-- name    : OptCorrEqEFG.proposition_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:48:57.868484+00:00
-- url     : https://prove2.me/theorems/cba63404-a0be-575f-a122-5de710f84ae5
-- title:
--   Proposition 1 — Σ_a τ(a)·δ(τ, a) = 0 at every information set
-- statement:
--   Let $G$ be an extensive-form game with perfect recall, $I$ an information set of player $i$ and $\tau$ a behavioral strategy profile. Then $\sum_{a\in A(I)}\tau(a)\cdot\delta(\tau,a)=0$.
--
--   Differences from the source:
--   - encoding: τ: 𝓘 → Δ(𝓐) with τ(I)(a) > 0 ⇒ a ∈ A(I) → values of τ on A(I) only; reason: the values off A(I) are 0 in the source
--   - encoding: players 1..n, abstract information sets and action sets → players Fin n, information sets and actions numbered 0, 1, …, the tree on a finite node type with labelled parent edges; reason: Lean convention; every finite game has such a description and renaming changes no instance
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 1, p. 19

import Mathlib
import Definitions.hex_89.hex_18.Def_OptCorrEqEFG_Behavioral

set_option autoImplicit false

namespace OptCorrEqEFG

open EFG

/-- **Proposition 1** (Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 1, p. 19; restated p. 54). Let `I` be an information
set and `τ` be a behavioral strategy profile. Then `Σ_{a ∈ A(I)} τ(a) · δ(τ, a) = 0`.

**Formalization Note.** The game is well-formed with perfect recall (standing assumption, p. 8);
`I` is an information set of player `i`; `δ` is `delta` (`0` when `I` is not reachable under
`τ|₋ᵢ`). -/
theorem proposition_1 {V : Type} [Fintype V] [DecidableEq V] (G : EFG V) (hG : G.WellFormed)
    (hPR : G.PerfectRecall) (τ : G.BProf) (hτ : G.IsBehavioral τ) (i : Fin G.n)
    (I : Fin (G.numInfo i)) :
    ∑ a, τ i I a * G.delta τ i I a = 0 := by sorry

end OptCorrEqEFG
