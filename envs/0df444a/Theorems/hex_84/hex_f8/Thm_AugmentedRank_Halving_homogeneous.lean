-- Prove2me | Theorems.hex_84.hex_f8.Thm_AugmentedRank_Halving_homogeneous
-- name    : AugmentedRank.Halving.homogeneous
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:24:17.221615+00:00
-- url     : https://prove2.me/theorems/84f8d740-7530-5a79-836f-5b66e93bd590
-- title:
--   Halving gives that the "order" function is homogeneous
-- statement:
--   Halving gives that the "order" function is homogeneous: if `x^a ∈ I^m` and `x^{Na} ∈ I^{Nm+1}`, then `x^a ∈ I^{m+1}`. (This is reducedness of `gr_I R` on monomials.)
--
--   _Role:_ part of a Lean formalisation of the main theorem of M. Nasernejad and J. T. Toledo, An augmented-rank criterion for normally torsion-freeness of square-free monomial ideals, arXiv:2612.01060: for a square-free monomial ideal I, if I^t = I^(t) for t up to ⌈r/2⌉ (r the mod-2 augmented rank), then I^t = I^(t) for all t. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/AugmentedRank/AugmentedRank/Basic.lean#L131-L151

import Mathlib
import Definitions.hex_e6.hex_43.Def_AR_Basic

open Finset
open AugmentedRank
variable {n : ℕ}
variable (E : Finset (Finset (Fin n)))
variable {E}

theorem AugmentedRank.Halving.homogeneous (hH : Halving E) {a : Fin n → ℕ} {m N : ℕ} (_hN : 0 < N)
    (h₁ : PowMem E m a) (h₂ : PowMem E (N * m + 1) (N • a)) : PowMem E (m + 1) a := by sorry
