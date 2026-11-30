-- Prove2me | Theorems.hex_c8.hex_12.Thm_Nikodym_LowerBound_PrivateFamily_lineIdeal_le_pointIdeal_b
-- name    : Nikodym.LowerBound.PrivateFamily.lineIdeal_le_pointIdeal_b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:03:38.161151+00:00
-- url     : https://prove2.me/theorems/c8128418-722d-58aa-aa6f-321c61d5b3f0
-- title:
--   Private Family: line Ideal le point Ideal b
-- statement:
--   Blueprint F05: the `e`-th line passes through its anchor.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L93-L95
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L93-L95

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
variable [Algebra F K]

theorem Nikodym.LowerBound.PrivateFamily.lineIdeal_le_pointIdeal_b (e : E) :
    P.lineIdeal (K := K) e ≤ pointIdeal (liftPt (P.b e)) := by sorry
