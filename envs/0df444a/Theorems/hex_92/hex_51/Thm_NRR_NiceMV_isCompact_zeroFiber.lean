-- Prove2me | Theorems.hex_92.hex_51.Thm_NRR_NiceMV_isCompact_zeroFiber
-- name    : NRR.NiceMV.isCompact_zeroFiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:54:40.831835+00:00
-- url     : https://prove2.me/theorems/925176e6-eac6-5476-98e2-87f70525d214
-- title:
--   Nice MV: is Compact zero Fiber
-- statement:
--   The Nice MV construction uses the is Compact zero Fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ZeroSet.lean#L54-L57
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ZeroSet.lean#L54-L57

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV

theorem NRR.NiceMV.isCompact_zeroFiber
    (φ : NiceMV X) (x : X) :
    IsCompact (φ.zeroFiber x) := by sorry
