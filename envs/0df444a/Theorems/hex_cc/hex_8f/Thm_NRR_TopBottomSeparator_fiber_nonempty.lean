-- Prove2me | Theorems.hex_cc.hex_8f.Thm_NRR_TopBottomSeparator_fiber_nonempty
-- name    : NRR.TopBottomSeparator.fiber_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:56:16.38936+00:00
-- url     : https://prove2.me/theorems/cc8fd75e-8323-5276-af7c-933bfc18113d
-- title:
--   Top Bottom Separator: fiber nonempty
-- statement:
--   The vertical fiber over `x` is nonempty.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Fibers.lean#L68-L72
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Fibers.lean#L68-L72

import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]

theorem NRR.TopBottomSeparator.fiber_nonempty
    (S : TopBottomSeparator X) (x : X) :
    {y : SignedInterval | (x, y) ∈ S.carrier}.Nonempty := by sorry
