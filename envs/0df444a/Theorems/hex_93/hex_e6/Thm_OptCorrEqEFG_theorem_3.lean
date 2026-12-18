-- Prove2me | Theorems.hex_93.hex_e6.Thm_OptCorrEqEFG_theorem_3
-- name    : OptCorrEqEFG.theorem_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:56:05.553964+00:00
-- url     : https://prove2.me/theorems/93e61191-5c33-5a7a-b32b-c4e170582845
-- title:
--   Theorem 3 — Threshold-NFCCE, -EFCE, -EFCCE, -AFCE, -AFCCE are NP-complete
-- statement:
--   The Threshold problems for NFCCE, EFCE, EFCCE, AFCE and AFCCE in multiplayer extensive-form games with chance nodes and the number of players given as input are NP-complete (each is in NP and NP-hard under polynomial-time many-one reductions).
--
--   Differences from the source:
--   - encoding: players 1..n, abstract information sets and action sets → players Fin n, information sets and actions numbered 0, 1, …, the tree on a finite node type with labelled parent edges; reason: Lean convention; every finite game has such a description and renaming changes no instance
--   - encoding: rationals and n in binary, encoding of games unspecified → one explicit injective binary code (published fNat/fRat/fList, two bits per letter); reason: any standard binary encoding; this one is linear in the bit size of the game
--   - encoding: linear objective ω: ℝⁿ → ℝ → ω(x) = Σ_i ω_i x_i with rational ω_i given in binary; reason: an input must be finite; rational coefficients as for all other numbers of the instance
--   - encoding: conditional expectations E_μ(U_i | ·) (quotients by the probability of the event) → inequalities multiplied out by the common denominator; reason: equivalent when the event has positive probability; when it has probability 0 the quotients are undefined and both sides are 0
--   - reading: NP-complete (reduction notion not stated) → published CookPvsNP.NPComplete: in NP and NP-hard under polynomial-time many-one reductions; reason: the standard notion
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Theorem 3, p. 7

import Mathlib
import Definitions.hex_b8.hex_b6.Def_OptCorrEqEFG_Problems
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs

set_option autoImplicit false

namespace OptCorrEqEFG

/-- **Theorem 3** (Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Theorem 3, p. 7; restated p. 16). The Threshold problem for NFCCE,
EFCE, EFCCE, AFCE and AFCCE in multiplayer extensive-form games with chance nodes and the number
of players given as input are NP-complete.

**Formalization Note.** Each problem is the language `thrLang (Threshold X)` of the binary codes of
the instances `(G, ω, λ)` (well-formed games with perfect recall, chance nodes allowed, `n` in the
input) having an X-equilibrium `μ` with `E_μ(ω) ≥ λ`. NP-completeness is the published
`CookPvsNP.NPComplete`: membership in NP and NP-hardness under polynomial-time many-one
reductions. -/
theorem theorem_3 :
    CookPvsNP.NPComplete (thrLang (Threshold nfcce)) ∧
    CookPvsNP.NPComplete (thrLang (Threshold efce)) ∧
    CookPvsNP.NPComplete (thrLang (Threshold efcce)) ∧
    CookPvsNP.NPComplete (thrLang (Threshold afce)) ∧
    CookPvsNP.NPComplete (thrLang (Threshold afcce)) := by sorry

end OptCorrEqEFG
