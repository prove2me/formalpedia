-- Prove2me | Theorems.hex_a4.hex_09.Thm_Erdos274_Step4Criterion_step4Crit_of_ge
-- name    : Erdos274.Step4Criterion.step4Crit_of_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:12.177495+00:00
-- url     : https://prove2.me/theorems/a4097bfd-a8ed-474e-97b1-e38e26c88572
-- title:
--   Step4 Criterion: step4 Crit of ge
-- statement:
--   **The criterion at every prime `p ≥ 256`.**  With `t³ ≤ p < (t+1)³`,
--   `t ≥ 6`: the primes `q ≤ t` give at most `t/(p+1) ≤ t⁻²` to `S_p`, the others
--   at most `∑_{n>t} n⁻³ ≤ 1/(2t²)`, and `1/(p−1) ≤ 1/(5t²)`; so
--   `S_p + 1/(p−1) ≤ 17/(10t²)`.  With `Π_p³ ≤ (35/8)³(2p+17)/17 ≤ (35/8)³·529p/4352`
--   and `(t+1)/t² ≤ 7/36`, the cube of the criterion is below `0.37`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L322-L443
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L322-L443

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

theorem Erdos274.Step4Criterion.step4Crit_of_ge {p : ℕ} (hp : p.Prime) (hge : 256 ≤ p) : step4Crit p := by sorry
