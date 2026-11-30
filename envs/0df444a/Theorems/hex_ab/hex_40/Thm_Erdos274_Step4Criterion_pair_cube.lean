-- Prove2me | Theorems.hex_ab.hex_40.Thm_Erdos274_Step4Criterion_pair_cube
-- name    : Erdos274.Step4Criterion.pair_cube
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:05.291874+00:00
-- url     : https://prove2.me/theorems/ab402d6f-ee98-4448-8e31-ff9dbe3c12de
-- title:
--   Step4 Criterion: pair cube
-- statement:
--   The pair factor: `f(m)³ ≤ (12m+5)/(12m−7)` at `m = M + 1`, cleared of
--   denominators.  Cleared, the difference of the two sides is a polynomial in
--   `M` whose coefficients are all positive, so `ring_nf` and `positivity` close
--   it; no coefficient is written down.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L182-L194
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L182-L194

module
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Criterion
open Finset PrimeOrder

theorem Erdos274.Step4Criterion.pair_cube (M : ℕ) :
    ((6 * ((M : ℚ) + 1) - 1) / (6 * ((M : ℚ) + 1) - 2) *
        ((6 * ((M : ℚ) + 1) + 1) / (6 * ((M : ℚ) + 1)))) ^ 3 * (12 * ((M : ℚ) + 1) - 7) ≤
      12 * ((M : ℚ) + 1) + 5 := by sorry
