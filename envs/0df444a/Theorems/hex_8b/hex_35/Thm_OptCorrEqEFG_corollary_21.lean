-- Prove2me | Theorems.hex_8b.hex_35.Thm_OptCorrEqEFG_corollary_21
-- name    : OptCorrEqEFG.corollary_21
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:56:40.854284+00:00
-- url     : https://prove2.me/theorems/8b35f077-a2db-5ab5-a077-d7c0b4cf78e5
-- title:
--   Corollary 21 — Any-NFCE in extensive-form games is in FixP
-- statement:
--   The Any problem for NFCE in extensive-form games is in FixP, a solution of a game being a behavioral profile $\tau$ whose product correlation plan $\boldsymbol\sigma\mapsto\prod_i\prod_{I}\tau(I)(\sigma_i(I))$ is an NFCE.
--
--   Differences from the source:
--   - encoding: players 1..n, abstract information sets and action sets → players Fin n, information sets and actions numbered 0, 1, …, the tree on a finite node type with labelled parent edges; reason: Lean convention; every finite game has such a description and renaming changes no instance
--   - encoding: encoding unspecified → one explicit injective code over a four-letter alphabet; reason: as for Theorem 5
--   - reading: "the Any problem for NFCE" (solution representation unstated; an NFCE may need exponential support) → solutions are behavioral profiles whose product correlation plan is an NFCE; reason: the corollary follows Theorem 5 without proof; a mixed (here behavioral) profile is a correlation plan (p. 18), and an explicit exponential-size plan could not be output by a polynomial-time SL-reduction
--   - encoding: conditional expectations E_μ(U_i | ·) (quotients by the probability of the event) → inequalities multiplied out by the common denominator; reason: equivalent when the event has positive probability; when it has probability 0 the quotients are undefined and both sides are 0
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Corollary 21, p. 57

import Mathlib
import Definitions.hex_b8.hex_b6.Def_OptCorrEqEFG_Problems
import Definitions.hex_58.hex_a4.Def_FixpReciprocal_FIXPComplete

set_option autoImplicit false

namespace OptCorrEqEFG

/-- **Corollary 21** (Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Corollary 21, p. 57). The Any problem for NFCE in extensive-form
games is in FixP.

**Formalization Note.** Any-NFCE is the search problem `anyNFCE`: instances are well-formed games
with perfect recall, and a solution is the vector of a behavioral profile `τ` whose product
correlation plan `prodPlan τ` is an NFCE (the representation is a reading; see the Formalization
Note of `Def_OptCorrEqEFG_Problems`). Membership is the published `FixpReciprocal.InFIXP`. -/
theorem corollary_21 : FixpReciprocal.InFIXP anyNFCE := by sorry

end OptCorrEqEFG
