-- Prove2me | Theorems.hex_d2.hex_1a.Thm_OptCorrEqEFG_lemma_8
-- name    : OptCorrEqEFG.lemma_8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:53:51.622564+00:00
-- url     : https://prove2.me/theorems/d21a7a7c-2147-51d5-a90d-0a96385ffc94
-- title:
--   Lemma 8 — at a fixed point of f every δ(τ, a) ≤ 0
-- statement:
--   Let $G$ be an extensive-form game with perfect recall and $\tau$ a behavioral strategy profile with $f(\tau)=\tau$. Then $\delta(\tau,a)\le0$ for every action $a$ (of every information set of every player).
--
--   Differences from the source:
--   - encoding: τ: 𝓘 → Δ(𝓐) with τ(I)(a) > 0 ⇒ a ∈ A(I) → values of τ on A(I) only; reason: the values off A(I) are 0 in the source
--   - encoding: players 1..n, abstract information sets and action sets → players Fin n, information sets and actions numbered 0, 1, …, the tree on a finite node type with labelled parent edges; reason: Lean convention; every finite game has such a description and renaming changes no instance
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Lemma 8, p. 19

import Mathlib
import Definitions.hex_89.hex_18.Def_OptCorrEqEFG_Behavioral

set_option autoImplicit false

namespace OptCorrEqEFG

open EFG

/-- **Lemma 8** (Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Lemma 8, p. 19; restated p. 54). Let `τ` be a fixed point of `f` and `a`
be an action. Then `δ(τ, a) ≤ 0`.

**Formalization Note.** `τ` is a behavioral strategy profile (`f` maps the set `T` of behavioral
profiles to itself, p. 54) with `fMap τ = τ`; `a` ranges over `A(I)` for every information set
`I` of every player. -/
theorem lemma_8 {V : Type} [Fintype V] [DecidableEq V] (G : EFG V) (hG : G.WellFormed)
    (hPR : G.PerfectRecall) (τ : G.BProf) (hτ : G.IsBehavioral τ) (hfix : G.fMap τ = τ)
    (i : Fin G.n) (I : Fin (G.numInfo i)) (a : Fin (G.numAct i I.val)) :
    G.delta τ i I a ≤ 0 := by sorry

end OptCorrEqEFG
