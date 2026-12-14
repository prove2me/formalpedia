-- Prove2me | Theorems.hex_4b.hex_12.Thm_ColourCodeMWD_lemma_5
-- name    : ColourCodeMWD.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:49.46838+00:00
-- url     : https://prove2.me/theorems/4b124169-87fe-53e7-957a-f8de9625f994
-- title:
--   Lemma 5 (corrected: with Y TRUE every assignment extends to a satisfying one) — the 3-SAT formula F′ with 2m clauses
-- statement:
--   Let $F$ be a 3-SAT formula in the variables $X_1,\dots,X_n$ with $m$ clauses, and let $F'$ be the formula of the proof, in the variables $Y, X_1,\dots,X_n, Z_1,\dots,Z_m$ (clause $C_i=\ell_1\lor\ell_2\lor\ell_3$ becomes $\ell_1\lor\ell_2\lor Z_i$ and $\ell_3\lor Y\lor\lnot Z_i$). Then
--
--   1. $F'$ is a 3-SAT formula with $2m$ clauses;
--   2. with $Y$ TRUE, every assignment of $X_1,\dots,X_n$ extends to an assignment satisfying $F'$ (so $F'$ is satisfiable whenever $Y$ is TRUE, whatever the $X_i$);
--   3. $F'$ is satisfiable with $Y$ FALSE if and only if $F$ is satisfiable.
--
--   Differences from the source:
--   - correction: F′ is (identically) TRUE if Y is TRUE → with Y TRUE every assignment of X₁..Xₙ extends (by Zᵢ = TRUE) to one satisfying F′; reason: false as printed for the proof's F′: F = (X1 ∨ X2 ∨ X3) gives F′ = (X1 ∨ X2 ∨ Z1) ∧ (X3 ∨ Y ∨ ¬Z1), falsified by Y = TRUE, X1 = X2 = X3 = Z1 = FALSE; Section VII uses only 'F′ is always satisfiable if Y is TRUE' (p. 10); no polynomial-time F′ can be identically TRUE when Y is TRUE and equisatisfiable with F when Y is FALSE unless P = NP (every clause would contain Y, leaving 2-SAT); evidence in DISPROOF.md
--   - generalization: there is a 3-SAT formula F′ → the explicit F′ of the proof (lemma5Formula F); reason: an explicit witness implies the existence claim; the bare existential would be trivially true by a non-constructive choice of F′
--   - encoding: variables X1..Xn, Z1..Zm; a formula with m clauses → Fin n, Fin m indexed from 0; a formula is a list of three-literal clauses and its number of clauses is the list length; reason: Lean convention; same formulas
-- source:
--   Walters, Turner, Minimum Weight Decoding in the Colour Code is NP-hard, arXiv:2603.04234v1, Lemma 5, p. 13

import Mathlib
import Definitions.hex_76.hex_67.Def_ColourCodeMWD_ThreeSAT

set_option autoImplicit false

namespace ColourCodeMWD

open MIPRE.SAT

/-- Walters–Turner, arXiv:2603.04234v1, Lemma 5, p. 13 (corrected: "identically TRUE if Y is
TRUE" becomes "every assignment of X₁, …, Xₙ with Y TRUE extends to a satisfying one").
For a 3-SAT formula `F` in `X₁, …, Xₙ` with `m` clauses, the formula `F′` of the proof, in
`Y, X₁, …, Xₙ, Z₁, …, Zₘ`, has `2m` clauses; with `Y` TRUE every assignment of the `Xᵢ`
extends to an assignment satisfying `F′`; and `F′` is satisfiable with `Y` FALSE iff `F` is
satisfiable. -/
theorem lemma_5 {n : ℕ} (F : ThreeSAT (Fin n)) :
    (lemma5Formula F).length = 2 * F.length ∧
    (∀ x : Fin n → Bool, ∃ w : PrimeVar n F.length → Bool,
      w PrimeVar.Y = true ∧ (∀ i, w (PrimeVar.X i) = x i) ∧ (lemma5Formula F).Holds w) ∧
    ((∃ w : PrimeVar n F.length → Bool, w PrimeVar.Y = false ∧ (lemma5Formula F).Holds w) ↔
      F.Satisfiable) := by sorry

end ColourCodeMWD
