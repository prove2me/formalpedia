-- Prove2me | Theorems.hex_56.hex_b5.Thm_AugmentedRank_PowMem_symbMem
-- name    : AugmentedRank.PowMem.symbMem
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:24:05.294245+00:00
-- url     : https://prove2.me/theorems/56b5ccde-fe40-5e7f-946e-bd6d2d4d15de
-- title:
--   The easy inclusion I^t ⊆ I^(t)
-- statement:
--   The easy inclusion `I^t ⊆ I^(t)`.
--
--   _Role:_ part of a Lean formalisation of the main theorem of M. Nasernejad and J. T. Toledo, An augmented-rank criterion for normally torsion-freeness of square-free monomial ideals, arXiv:2612.01060: for a square-free monomial ideal I, if I^t = I^(t) for t up to ⌈r/2⌉ (r the mod-2 augmented rank), then I^t = I^(t) for all t. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/AugmentedRank/AugmentedRank/Basic.lean#L103-L120

import Mathlib
import Definitions.hex_e6.hex_43.Def_AR_Basic

open Finset
open AugmentedRank
variable {n : ℕ}
variable (E : Finset (Finset (Fin n)))
variable {E}

theorem AugmentedRank.PowMem.symbMem {t : ℕ} {a : Fin n → ℕ} (h : PowMem E t a) : SymbMem E t a := by sorry
