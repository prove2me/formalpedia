-- Prove2me | Theorems.hex_4e.hex_1f.Thm_AugmentedRank_pow_eq_symbolicPow_of_le_dim
-- name    : AugmentedRank.pow_eq_symbolicPow_of_le_dim
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:24:49.396623+00:00
-- url     : https://prove2.me/theorems/4e1f79af-71cb-5133-a9d6-f2813135c111
-- title:
--   Corollary 3.1
-- statement:
--   **Corollary 3.1.** It suffices to check `t ≤ ⌈(n+1)/2⌉`.
--
--   _Role:_ part of a Lean formalisation of the main theorem of M. Nasernejad and J. T. Toledo, An augmented-rank criterion for normally torsion-freeness of square-free monomial ideals, arXiv:2612.01060: for a square-free monomial ideal I, if I^t = I^(t) for t up to ⌈r/2⌉ (r the mod-2 augmented rank), then I^t = I^(t) for all t. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/AugmentedRank/AugmentedRank/Ideal.lean#L287-L292

import Mathlib
import Definitions.hex_1a.hex_4a.Def_AR_Ideal

open Finset MvPolynomial Pointwise
open AugmentedRank
variable {n : ℕ} {K : Type*} [Field K]

theorem AugmentedRank.pow_eq_symbolicPow_of_le_dim (E : Finset (Finset (Fin n)))
    (h : ∀ t, 1 ≤ t → t ≤ (n + 2) / 2 → sqfreeIdeal K E ^ t = symbolicPow (sqfreeIdeal K E) t)
    (t : ℕ) : sqfreeIdeal K E ^ t = symbolicPow (sqfreeIdeal K E) t := by sorry
