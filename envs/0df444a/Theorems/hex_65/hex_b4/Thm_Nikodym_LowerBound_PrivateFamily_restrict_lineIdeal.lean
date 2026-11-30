-- Prove2me | Theorems.hex_65.hex_b4.Thm_Nikodym_LowerBound_PrivateFamily_restrict_lineIdeal
-- name    : Nikodym.LowerBound.PrivateFamily.restrict_lineIdeal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:47:43.651824+00:00
-- url     : https://prove2.me/theorems/65b4dab8-548b-5c73-9985-d6cb927130d6
-- title:
--   Private Family: restrict line Ideal
-- statement:
--   Blueprint C06: the line ideals of the subfamily `P.restrict s` are the line ideals of `P`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Counting/Components.lean#L47-L49
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Counting/Components.lean#L47-L49

import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_f3.hex_2f.Def_Nikodym_LowerBound_Arithmetic_WeightedSelection
import Definitions.hex_6a.hex_c8.Def_Nikodym_LowerBound_Counting_Components
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
open Nikodym.LowerBound.PrivateFamily
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] {E : Type*} [Fintype E] [Algebra F K] (P : PrivateFamily F d E)

theorem Nikodym.LowerBound.PrivateFamily.restrict_lineIdeal (s : Finset E) (e : s) :
    (P.restrict s).lineIdeal (K := K) e = P.lineIdeal (K := K) e := by sorry

attribute [defeq] Nikodym.LowerBound.PrivateFamily.restrict_lineIdeal
