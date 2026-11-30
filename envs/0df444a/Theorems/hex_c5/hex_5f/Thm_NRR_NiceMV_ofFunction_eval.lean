-- Prove2me | Theorems.hex_c5.hex_5f.Thm_NRR_NiceMV_ofFunction_eval
-- name    : NRR.NiceMV.ofFunction_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:50:21.922355+00:00
-- url     : https://prove2.me/theorems/c55ff8d8-6f01-56d1-b151-e01ad3cdef9b
-- title:
--   Nice MV: of Function eval
-- statement:
--   The Nice MV construction uses the of Function eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Nice.lean#L94-L100
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Nice.lean#L94-L100

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV

theorem NRR.NiceMV.ofFunction_eval
    (f : X → SignedInterval → ℝ)
    (hf : Continuous fun z : X × SignedInterval => f z.1 z.2)
    (hleft : ∀ x, f x SignedInterval.left < 0)
    (hright : ∀ x, 0 < f x SignedInterval.right)
    (x : X) (y : SignedInterval) :
    (ofFunction f hf hleft hright).eval x y = f x y := by sorry

attribute [defeq] NRR.NiceMV.ofFunction_eval
