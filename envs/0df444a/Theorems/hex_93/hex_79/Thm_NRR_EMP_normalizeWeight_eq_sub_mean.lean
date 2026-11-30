-- Prove2me | Theorems.hex_93.hex_79.Thm_NRR_EMP_normalizeWeight_eq_sub_mean
-- name    : NRR.EMP.normalizeWeight_eq_sub_mean
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:04:55.415543+00:00
-- url     : https://prove2.me/theorems/93790815-6521-4bcd-b969-33f0198e65e7
-- title:
--   EMP: normalize Weight eq sub mean
-- statement:
--   Definitional unfolding of `normalizeWeight`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightSpace.lean#L88-L90
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightSpace.lean#L88-L90

import Mathlib
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
set_option autoImplicit true
open NRR
variable {n : ℕ}
open NRR.EMP

theorem NRR.EMP.normalizeWeight_eq_sub_mean
    (w : Fin n → ℝ) :
    EMP.normalizeWeight w = fun i => w i - EMP.weightMean w := by sorry
