-- Prove2me | Theorems.hex_62.hex_83.Thm_NRR_TopBottomSeparator_exists_mem_fiber
-- name    : NRR.TopBottomSeparator.exists_mem_fiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:51:51.066131+00:00
-- url     : https://prove2.me/theorems/62835e82-e31d-555b-a2e7-a84f42e4daba
-- title:
--   Top Bottom Separator: exists mem fiber
-- statement:
--   Every vertical fiber over `x` meets the carrier of the separator.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Fibers.lean#L39-L65
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Fibers.lean#L39-L65

import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]

theorem NRR.TopBottomSeparator.exists_mem_fiber
    (S : TopBottomSeparator X) (x : X) :
    ∃ y : SignedInterval, (x, y) ∈ S.carrier := by sorry
