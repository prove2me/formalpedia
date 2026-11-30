-- Prove2me | Theorems.hex_b2.hex_7c.Thm_NRR_EMP_equalAreaTarget_apply
-- name    : NRR.EMP.equalAreaTarget_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:06:21.968136+00:00
-- url     : https://prove2.me/theorems/b27cae17-3f52-5f06-8f68-a5dbc3cc5762
-- title:
--   EMP: equal Area Target apply
-- statement:
--   The EMP construction uses the equal Area Target apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/AreaVectorTarget.lean#L61-L63
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/AreaVectorTarget.lean#L61-L63

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP

theorem NRR.EMP.equalAreaTarget_apply
    (K : Geometry.ConvexBody Plane) (n : ℕ) (i : Fin n) :
    equalAreaTarget K n i = K.area / n := by sorry

attribute [defeq] NRR.EMP.equalAreaTarget_apply
