-- Prove2me | Theorems.hex_63.hex_0c.Thm_Nikodym_LowerBound_PrivateFamily_b_mem_anchors
-- name    : Nikodym.LowerBound.PrivateFamily.b_mem_anchors
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:10:32.619469+00:00
-- url     : https://prove2.me/theorems/630c8a8b-78b9-5ca8-876a-a02ff32fe533
-- title:
--   Private Family: b mem anchors
-- statement:
--   Blueprint F05: every anchor lies in `B₀`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L182-L183
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L182-L183

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)

theorem Nikodym.LowerBound.PrivateFamily.b_mem_anchors (e : E) : P.b e ∈ P.anchors := by sorry
