-- Prove2me | Theorems.hex_be.hex_c3.Thm_NRR_TopBottomSeparator_pullback_toNiceMV_zeroSet
-- name    : NRR.TopBottomSeparator.pullback_toNiceMV_zeroSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:03:32.350232+00:00
-- url     : https://prove2.me/theorems/bec36908-75b8-575e-85e2-b01b4ec68fb8
-- title:
--   Top Bottom Separator: pullback to Nice MV zero Set
-- statement:
--   The Top Bottom Separator construction uses the pullback to Nice MV zero Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/ToNiceMV.lean#L92-L99
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/ToNiceMV.lean#L92-L99

import Definitions.hex_3d.hex_e6.Def_NRR_Multivalued_Separator_SignedDistance
import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
import Definitions.hex_6e.hex_08.Def_NRR_Multivalued_Separator_ToNiceMV
set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator

theorem NRR.TopBottomSeparator.pullback_toNiceMV_zeroSet
    {X Y : Type*}
    [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [Nonempty Y]
    (S : TopBottomSeparator X) (f : C(Y, X)) :
    (S.pullback f).toNiceMV.zeroSet =
      (S.toNiceMV.pullback f).zeroSet := by sorry
