-- Prove2me | Theorems.hex_4b.hex_3e.Thm_ProbabilityTheory_LevyTriplet_eq_of_exponent_eq
-- name    : ProbabilityTheory.LevyTriplet.eq_of_exponent_eq
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-25T23:31:10.568913+00:00
-- url     : https://prove2.me/theorems/4b3eccba-2bba-5441-bd6b-901726914c03
-- title:
--   Uniqueness of the Lévy triplet from its exponent
-- statement:
--   Two real Lévy triplets with equal characteristic exponents are equal, using the fixed truncation convention.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/InfinitelyDivisible/LevyKhintchine.lean#L874-L877

import Definitions.hex_0e.hex_8e.Def_SourceProof_1a692c64413256141ec63577

open ProbabilityTheory Filter MeasureTheory
open scoped ENNReal NNReal Topology

theorem ProbabilityTheory.LevyTriplet.eq_of_exponent_eq {η ξ : LevyTriplet} (h : η.exponent = ξ.exponent) : η = ξ := by sorry
