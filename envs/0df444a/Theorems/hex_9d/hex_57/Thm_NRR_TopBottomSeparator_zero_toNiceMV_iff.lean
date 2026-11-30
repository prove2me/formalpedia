-- Prove2me | Theorems.hex_9d.hex_57.Thm_NRR_TopBottomSeparator_zero_toNiceMV_iff
-- name    : NRR.TopBottomSeparator.zero_toNiceMV_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:03:34.487157+00:00
-- url     : https://prove2.me/theorems/9d575ad7-a2ac-52bf-875a-ce73172d975d
-- title:
--   Top Bottom Separator: zero to Nice MV iff
-- statement:
--   The Top Bottom Separator construction uses the zero to Nice MV iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/ToNiceMV.lean#L44-L49
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/ToNiceMV.lean#L44-L49

import Definitions.hex_3d.hex_e6.Def_NRR_Multivalued_Separator_SignedDistance
import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
import Definitions.hex_6e.hex_08.Def_NRR_Multivalued_Separator_ToNiceMV
set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [MetricSpace X] [Nonempty X]

theorem NRR.TopBottomSeparator.zero_toNiceMV_iff
    (S : TopBottomSeparator X)
    (x : X) (t : SignedInterval) :
    S.toNiceMV.Zero x t ↔ (x, t) ∈ S.carrier := by sorry
