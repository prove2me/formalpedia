-- Prove2me | Theorems.hex_80.hex_6a.Thm_AugmentedRank_pow_eq_symbolicPow_iff
-- name    : AugmentedRank.pow_eq_symbolicPow_iff
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:24:33.358575+00:00
-- url     : https://prove2.me/theorems/806a6007-03fc-546f-96ec-ae5044f59aaf
-- title:
--   I^t = I^(t) iff every exponent vector in I^(t) is in I^t
-- statement:
--   `I^t = I^(t)` iff every exponent vector in `I^(t)` is in `I^t`.
--
--   _Role:_ part of a Lean formalisation of the main theorem of M. Nasernejad and J. T. Toledo, An augmented-rank criterion for normally torsion-freeness of square-free monomial ideals, arXiv:2612.01060: for a square-free monomial ideal I, if I^t = I^(t) for t up to ⌈r/2⌉ (r the mod-2 augmented rank), then I^t = I^(t) for all t. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/AugmentedRank/AugmentedRank/Ideal.lean#L262-L276

import Mathlib
import Definitions.hex_1a.hex_4a.Def_AR_Ideal

open Finset MvPolynomial Pointwise
open AugmentedRank
variable {n : ℕ} {K : Type*} [Field K]

theorem AugmentedRank.pow_eq_symbolicPow_iff {E : Finset (Finset (Fin n))} {t : ℕ} :
    sqfreeIdeal K E ^ t = symbolicPow (sqfreeIdeal K E) t ↔
      ∀ a : Fin n → ℕ, SymbMem E t a → PowMem E t a := by sorry
