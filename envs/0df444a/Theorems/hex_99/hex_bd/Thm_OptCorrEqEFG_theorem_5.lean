-- Prove2me | Theorems.hex_99.hex_bd.Thm_OptCorrEqEFG_theorem_5
-- name    : OptCorrEqEFG.theorem_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:56:22.660181+00:00
-- url     : https://prove2.me/theorems/99bd5fa0-398d-57ac-88f9-deebf541255a
-- title:
--   Theorem 5 — Any-Nash in extensive-form games is FixP-complete
-- statement:
--   The Any-Nash problem in extensive-form games — given an extensive-form game with perfect recall, find a Nash equilibrium (as the vector of its behavioral strategy probabilities) — is FixP-complete: it SL-reduces to a basic FIXP problem, and every problem in FIXP SL-reduces to it (Etessami and Yannakakis 2010).
--
--   Differences from the source:
--   - encoding: players 1..n, abstract information sets and action sets → players Fin n, information sets and actions numbered 0, 1, …, the tree on a finite node type with labelled parent edges; reason: Lean convention; every finite game has such a description and renaming changes no instance
--   - encoding: rationals and n in binary, encoding unspecified → one explicit injective code over a four-letter alphabet (published fNat/fRat/fList); reason: the published RealSearch requires an injective code; this one is linear in the bit size
--   - reading: "Any-Nash" (solution representation unstated) → solutions are the vectors (τ(I)(a)) of behavioral Nash equilibria, one coordinate per (player, information set, action); reason: the paper works with behavioral strategies "since they are able to represent mixed strategies with exponential support in polynomial size" (p. 18) and its FixP map acts on behavioral profiles
--   - reading: FixP-complete (Etessami–Yannakakis) → published FixpReciprocal.FIXPComplete with SL-reductions; reason: the class and reduction notion of Etessami and Yannakakis (2010)
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Theorem 5, p. 7

import Mathlib
import Definitions.hex_b8.hex_b6.Def_OptCorrEqEFG_Problems
import Definitions.hex_58.hex_a4.Def_FixpReciprocal_FIXPComplete

set_option autoImplicit false

namespace OptCorrEqEFG

/-- **Theorem 5** (Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Theorem 5, p. 7; restated pp. 19, 52). The Any-Nash problem in
extensive-form games is FixP-complete.

**Formalization Note.** Any-Nash is the search problem `anyNash`: instances are well-formed games
with perfect recall in their binary code, solutions are the vectors `(τ(I)(a))` of behavioral Nash
equilibria. FixP-completeness is the published `FixpReciprocal.FIXPComplete` (Etessami and
Yannakakis 2010): SL-reducible to a basic FIXP problem, and every FIXP problem SL-reduces to it. -/
theorem theorem_5 : FixpReciprocal.FIXPComplete anyNash := by sorry

end OptCorrEqEFG
