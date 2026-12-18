-- Prove2me | Theorems.hex_aa.hex_db.Thm_SimpleDynMech_strict_lottery_implementation
-- name    : SimpleDynMech.strict_lottery_implementation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:53:16.662488+00:00
-- url     : https://prove2.me/theorems/aadbf950-5d5d-508c-919c-aa3376cef9a3
-- title:
--   Implementing a two-cut allocation by a strict price-and-lottery menu
-- statement:
--   Suppose a feasible mechanism assigns a mixture of two cutoff rules in every period. Whenever partial and certain service coexist, assume two distinct types receive partial service. Then there exists a feasible mechanism with the same revenue that offers a posted price and a lottery at a strictly lower per-unit price in every period. This converts the sparse allocation result into an explicit menu, including when successive discount factors are equal.
-- source:
--   Correa, Cristi and Vargas Koch, https://arxiv.org/pdf/2410.11738v1, proof of Theorem 1, pp. 17–18, menu implementation and equality case.

import Definitions.hex_f3.hex_e1.Def_SimpleDynMech_LotteryTies
import Definitions.hex_fc.hex_d2.Def_SimpleDynMech_MenuShapes
open SimpleDynMech Set

theorem SimpleDynMech.strict_lottery_implementation (m : Market) (M : Mechanism m) (hF : IsFeasible M)
    (hc : ∀ t < m.T, CutMixture 2 (M.r t)) (hl : ∀ t < m.T, HasLotteryInterval (M.r t)) :
    ∃ N : Mechanism m, IsFeasible N ∧ revenue N = revenue M ∧ IsPriceLotteryMech N := by sorry
