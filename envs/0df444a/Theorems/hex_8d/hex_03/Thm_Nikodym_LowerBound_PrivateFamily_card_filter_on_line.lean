-- Prove2me | Theorems.hex_8d.hex_03.Thm_Nikodym_LowerBound_PrivateFamily_card_filter_on_line
-- name    : Nikodym.LowerBound.PrivateFamily.card_filter_on_line
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:44:51.741556+00:00
-- url     : https://prove2.me/theorems/8d03828e-817d-4abe-9fbe-d67ffd2192d6
-- title:
--   Private Family: card filter on line
-- statement:
--   Blueprint F05: exactly one index of the family has its anchor on the line of `e`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L197-L200
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L197-L200

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)

theorem Nikodym.LowerBound.PrivateFamily.card_filter_on_line (e : E)
    [DecidablePred fun f : E ↦ ∃ t : F, P.b f = P.b e + t • P.v e] :
    #(univ.filter fun f : E ↦ ∃ t : F, P.b f = P.b e + t • P.v e) = 1 := by sorry
