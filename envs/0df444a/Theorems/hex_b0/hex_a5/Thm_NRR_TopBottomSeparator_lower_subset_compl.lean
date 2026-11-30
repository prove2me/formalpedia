-- Prove2me | Theorems.hex_b0.hex_a5.Thm_NRR_TopBottomSeparator_lower_subset_compl
-- name    : NRR.TopBottomSeparator.lower_subset_compl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:53:14.156976+00:00
-- url     : https://prove2.me/theorems/b0a58bdf-b309-5f5b-a621-20e1b2facdc3
-- title:
--   Top Bottom Separator: lower subset compl
-- statement:
--   The lower region is contained in the carrier complement.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Basic.lean#L65-L69
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Basic.lean#L65-L69

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]

theorem NRR.TopBottomSeparator.lower_subset_compl
    (S : TopBottomSeparator X) :
    S.lower ⊆ S.carrierᶜ := by sorry
