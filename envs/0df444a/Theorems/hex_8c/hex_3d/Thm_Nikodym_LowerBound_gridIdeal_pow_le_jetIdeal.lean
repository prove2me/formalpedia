-- Prove2me | Theorems.hex_8c.hex_3d.Thm_Nikodym_LowerBound_gridIdeal_pow_le_jetIdeal
-- name    : Nikodym.LowerBound.gridIdeal_pow_le_jetIdeal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:31.729863+00:00
-- url     : https://prove2.me/theorems/8c3d225f-9878-472f-b876-f73cfd7ddc35
-- title:
--   Lower Bound: grid Ideal pow le jet Ideal
-- statement:
--   Blueprint G03 (bridge to G02): `J ^ r ≤ I + 𝔪_{ι x} ^ r` for the grid ideal `J`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Jets.lean#L77-L79
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Jets.lean#L77-L79

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ)

theorem Nikodym.LowerBound.gridIdeal_pow_le_jetIdeal (x : Fin d → F) :
    gridIdeal (fun _ ↦ gridPoly F K) ^ r ≤ jetIdeal I (liftPt x) r := by sorry
