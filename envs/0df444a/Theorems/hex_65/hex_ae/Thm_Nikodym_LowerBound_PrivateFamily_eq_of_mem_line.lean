-- Prove2me | Theorems.hex_65.hex_ae.Thm_Nikodym_LowerBound_PrivateFamily_eq_of_mem_line
-- name    : Nikodym.LowerBound.PrivateFamily.eq_of_mem_line
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:14:53.269114+00:00
-- url     : https://prove2.me/theorems/65ae8b4a-f7e8-56ed-a0e4-9c11c93e75ca
-- title:
--   Private Family: eq of mem line
-- statement:
--   Blueprint F05: an index whose anchor lies on the line of `e` is `e` itself.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L59-L61
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L59-L61

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)

theorem Nikodym.LowerBound.PrivateFamily.eq_of_mem_line {e f : E} (h : ∃ t : F, P.b f = P.b e + t • P.v e) : f = e := by sorry
