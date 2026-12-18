-- Prove2me | Theorems.hex_bb.hex_62.Thm_OptCorrEqEFG_theorem_4
-- name    : OptCorrEqEFG.theorem_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:55:53.584733+00:00
-- url     : https://prove2.me/theorems/bb623ee6-c306-5480-a84b-627eb6ac4935
-- title:
--   Theorem 4 — Threshold-AFCE/AFCCE are NP-complete, even for two-player games without chance; pure AFCE/AFCCE existence is NP-complete there
-- statement:
--   (1) The Threshold problems for AFCE and for AFCCE in extensive-form games are NP-complete. (2) They remain NP-complete when restricted to two-player games without chance nodes. (3) On two-player games without chance nodes, deciding whether a pure AFCE exists, and deciding whether a pure AFCCE exists, are NP-complete.
--
--   Differences from the source:
--   - encoding: players 1..n, abstract information sets and action sets → players Fin n, information sets and actions numbered 0, 1, …, the tree on a finite node type with labelled parent edges; reason: Lean convention; every finite game has such a description and renaming changes no instance
--   - encoding: rationals and n in binary, encoding of games unspecified → one explicit injective binary code (published fNat/fRat/fList, two bits per letter); reason: any standard binary encoding; this one is linear in the bit size of the game
--   - encoding: linear objective ω: ℝⁿ → ℝ → ω(x) = Σ_i ω_i x_i with rational ω_i given in binary; reason: an input must be finite; rational coefficients as for all other numbers of the instance
--   - encoding: conditional expectations E_μ(U_i | ·) (quotients by the probability of the event) → inequalities multiplied out by the common denominator; reason: equivalent when the event has positive probability; when it has probability 0 the quotients are undefined and both sides are 0
--   - reading: "NP-complete, even for two-player games without chance nodes" → NP-completeness of both the unrestricted problems and the problems restricted to instances with n = 2 and no chance node; reason: "even for" asserts the claim on the full class and on the restricted class
--   - reading: "the Any problems for pure AFCE and AFCCE" → the decision problems "does the game have a pure AFCE (resp. AFCCE)?"; reason: p. 3: for pure equilibria the Any problem is "determining whether such an equilibrium exists"
--   - reading: NP-complete (reduction notion not stated) → published CookPvsNP.NPComplete: in NP and NP-hard under polynomial-time many-one reductions; reason: the standard notion
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Theorem 4, p. 7

import Mathlib
import Definitions.hex_b8.hex_b6.Def_OptCorrEqEFG_Problems
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs

set_option autoImplicit false

namespace OptCorrEqEFG

/-- **Theorem 4** (Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Theorem 4, p. 7; restated pp. 17, 49). The Threshold problems for AFCE
and AFCCE in extensive-form games are NP-complete, even for two-player games without chance nodes.
Moreover, the Any problems for pure AFCE and AFCCE in this setting are also NP-complete.

**Formalization Note.** Six NP-completeness claims (published `CookPvsNP.NPComplete`): the
Threshold problems for AFCE and AFCCE on all instances; the same problems restricted to
instances whose game has two players and no chance node (`TwoPlayerNoChance`; the language holds
the codes of the restricted yes-instances only); and, on two-player games without chance nodes,
the problems "does the game have a pure AFCE (resp. AFCCE)?", a pure equilibrium being a pure
profile whose Dirac correlation plan is an equilibrium. -/
theorem theorem_4 :
    CookPvsNP.NPComplete (thrLang (Threshold afce)) ∧
    CookPvsNP.NPComplete (thrLang (Threshold afcce)) ∧
    CookPvsNP.NPComplete (thrLang fun x => x.1.game.TwoPlayerNoChance ∧ Threshold afce x) ∧
    CookPvsNP.NPComplete (thrLang fun x => x.1.game.TwoPlayerNoChance ∧ Threshold afcce x) ∧
    CookPvsNP.NPComplete (gameLang fun d => d.1.TwoPlayerNoChance ∧ AnyPure afce d) ∧
    CookPvsNP.NPComplete (gameLang fun d => d.1.TwoPlayerNoChance ∧ AnyPure afcce d) := by sorry

end OptCorrEqEFG
