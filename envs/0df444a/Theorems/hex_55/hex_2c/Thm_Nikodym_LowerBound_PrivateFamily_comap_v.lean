-- Prove2me | Theorems.hex_55.hex_2c.Thm_Nikodym_LowerBound_PrivateFamily_comap_v
-- name    : Nikodym.LowerBound.PrivateFamily.comap_v
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:28:21.223619+00:00
-- url     : https://prove2.me/theorems/552c7c49-c89c-4964-ae90-a010484140d3
-- title:
--   Private Family: comap v
-- statement:
--   Blueprint F05: directions of the pulled-back family.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L145-L147
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L145-L147

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)

theorem Nikodym.LowerBound.PrivateFamily.comap_v {E' : Type*} [Fintype E'] (g : E' → E) (hg : Function.Injective g) (e : E') :
    (P.comap g hg).v e = P.v (g e) := by sorry

attribute [defeq] Nikodym.LowerBound.PrivateFamily.comap_v
