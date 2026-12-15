-- Prove2me | Theorems.hex_7a.hex_ba.Thm_AugmentedRank_mem_sqfreeIdeal_pow_iff
-- name    : AugmentedRank.mem_sqfreeIdeal_pow_iff
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:24:34.449476+00:00
-- url     : https://prove2.me/theorems/7aba139c-4ca4-51fd-a32e-c103849b3c5e
-- title:
--   I^t is the monomial ideal of the exponent vectors described by PowMem
-- statement:
--   `I^t` is the monomial ideal of the exponent vectors described by `PowMem`.
--
--   _Role:_ part of a Lean formalisation of the main theorem of M. Nasernejad and J. T. Toledo, An augmented-rank criterion for normally torsion-freeness of square-free monomial ideals, arXiv:2612.01060: for a square-free monomial ideal I, if I^t = I^(t) for t up to ⌈r/2⌉ (r the mod-2 augmented rank), then I^t = I^(t) for all t. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/AugmentedRank/AugmentedRank/Ideal.lean#L91-L101

import Mathlib
import Definitions.hex_1a.hex_4a.Def_AR_Ideal

open Finset MvPolynomial Pointwise
open AugmentedRank
variable {n : ℕ} {K : Type*} [Field K]

theorem AugmentedRank.mem_sqfreeIdeal_pow_iff {E : Finset (Finset (Fin n))} {t : ℕ}
    {f : MvPolynomial (Fin n) K} :
    f ∈ sqfreeIdeal K E ^ t ↔ ∀ s ∈ f.support, PowMem E t s := by sorry
