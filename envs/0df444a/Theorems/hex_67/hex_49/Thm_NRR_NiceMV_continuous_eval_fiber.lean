-- Prove2me | Theorems.hex_67.hex_49.Thm_NRR_NiceMV_continuous_eval_fiber
-- name    : NRR.NiceMV.continuous_eval_fiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:53:04.602848+00:00
-- url     : https://prove2.me/theorems/6749f393-e99a-56d5-a3d9-1fc0a0c6b834
-- title:
--   Nice MV: continuous eval fiber
-- statement:
--   Continuity of the observable along a single vertical fiber.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ZeroSet.lean#L40-L42
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ZeroSet.lean#L40-L42

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV

theorem NRR.NiceMV.continuous_eval_fiber (φ : NiceMV X) (x : X) :
    Continuous fun y : SignedInterval => φ.eval x y := by sorry
