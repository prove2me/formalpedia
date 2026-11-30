-- Prove2me | Theorems.hex_7d.hex_e0.Thm_Nikodym_LowerBound_PrivateFamily_comap_b
-- name    : Nikodym.LowerBound.PrivateFamily.comap_b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:27:20.68619+00:00
-- url     : https://prove2.me/theorems/7de0c194-9ef4-5534-a3f9-8252236223bf
-- title:
--   Private Family: comap b
-- statement:
--   Blueprint F05: anchors of the pulled-back family.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L139-L141
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L139-L141

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)

theorem Nikodym.LowerBound.PrivateFamily.comap_b {E' : Type*} [Fintype E'] (g : E' → E) (hg : Function.Injective g) (e : E') :
    (P.comap g hg).b e = P.b (g e) := by sorry

attribute [defeq] Nikodym.LowerBound.PrivateFamily.comap_b
