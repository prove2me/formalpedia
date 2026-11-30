-- Prove2me | Theorems.hex_da.hex_5f.Thm_Nikodym_LowerBound_PrivateFamily_filter_on_line_eq
-- name    : Nikodym.LowerBound.PrivateFamily.filter_on_line_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:12:23.969231+00:00
-- url     : https://prove2.me/theorems/da5f96f4-b201-5efc-8d7f-693adea76780
-- title:
--   Private Family: filter on line eq
-- statement:
--   Blueprint F05: the indices whose anchor lies on the line of `e` form the singleton `{e}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L190-L194
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L190-L194

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)

theorem Nikodym.LowerBound.PrivateFamily.filter_on_line_eq (e : E) [DecidablePred fun f : E ↦ ∃ t : F, P.b f = P.b e + t • P.v e] :
    (univ.filter fun f : E ↦ ∃ t : F, P.b f = P.b e + t • P.v e) = {e} := by sorry
