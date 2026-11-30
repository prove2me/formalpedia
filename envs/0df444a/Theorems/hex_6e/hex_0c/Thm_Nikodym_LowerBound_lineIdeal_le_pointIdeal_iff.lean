-- Prove2me | Theorems.hex_6e.hex_0c.Thm_Nikodym_LowerBound_lineIdeal_le_pointIdeal_iff
-- name    : Nikodym.LowerBound.lineIdeal_le_pointIdeal_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:41:44.580735+00:00
-- url     : https://prove2.me/theorems/6e0c0e23-db19-43c7-addd-311d24bd2024
-- title:
--   Lower Bound: line Ideal le point Ideal iff
-- statement:
--   Blueprint F04: for `v ≠ 0`, `λ_{b,v} ≤ 𝔪ₓ` iff `x` lies on the line `T ↦ b + T v`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L306-L310
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L306-L310

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem Nikodym.LowerBound.lineIdeal_le_pointIdeal_iff {v : Fin d → K} (hv : v ≠ 0) {x : Fin d → K} :
    lineIdeal b v ≤ pointIdeal x ↔ ∃ a : K, x = b + a • v := by sorry
