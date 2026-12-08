-- Prove2me | Theorems.hex_60.hex_bb.Thm_Prove2MeZhuJacobiStirling_negative_coefficient
-- name    : Prove2MeZhuJacobiStirling.negative_coefficient
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T03:26:35.436673+00:00
-- url     : https://prove2.me/theorems/60bbe583-b871-543b-8db6-015efc78763c
-- title:
--   A negative coefficient in the first three-by-three minor
-- statement:
--   The coefficient of a² b⁰ x⁴ in the determinant from rows and columns zero, one and two is −4, so the full coefficientwise Hankel conjecture fails. [Original source](https://arxiv.org/pdf/2202.03793#page=24) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/zhu-jacobi-stirling/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/zhu-jacobi-stirling/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/ZhuJacobiStirling.lean)
-- source:
--   Bao-Xuan Zhu, Coefficientwise Hankel-total positivity, §5.2 immediately after (5.10), DOI 10.1016/j.aim.2024.109695, https://arxiv.org/pdf/2202.03793#page=24

import Definitions.hex_3e.hex_ba.Def_Prove2MeZhuJacobiStirling

open Prove2MeZhuJacobiStirling

open scoped BigOperators

theorem Prove2MeZhuJacobiStirling.negative_coefficient :
    (minor (fun i : Fin 3 => i.val) (fun j : Fin 3 => j.val)).coeff
      (Finsupp.single 0 2 + Finsupp.single 2 4) = -4 ∧ ¬ CoefficientwisePositive := by sorry
