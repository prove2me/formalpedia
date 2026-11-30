-- Prove2me | Theorems.hex_b7.hex_c7.Thm_NRR_TopBottomSeparator_carrier_nonempty
-- name    : NRR.TopBottomSeparator.carrier_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:52:34.687924+00:00
-- url     : https://prove2.me/theorems/b7c75079-8553-51c6-b09b-e8bbc2c3f0c7
-- title:
--   Top Bottom Separator: carrier nonempty
-- statement:
--   The carrier is nonempty whenever `X` is nonempty.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Fibers.lean#L75-L79
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Fibers.lean#L75-L79

import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]

theorem NRR.TopBottomSeparator.carrier_nonempty
    [Nonempty X] (S : TopBottomSeparator X) :
    S.carrier.Nonempty := by sorry
