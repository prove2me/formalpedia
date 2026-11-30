-- Prove2me | Theorems.hex_5a.hex_da.Thm_NRR_NiceMV_ofObservable_zero_iff
-- name    : NRR.NiceMV.ofObservable_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:55:25.734081+00:00
-- url     : https://prove2.me/theorems/5ada6bec-9d43-5f36-bd88-16bc097c2d90
-- title:
--   Nice MV: of Observable zero iff
-- statement:
--   The Nice MV construction uses the of Observable zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Operations.lean#L94-L98
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Operations.lean#L94-L98

import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
set_option autoImplicit true
open NRR
open NRR.NiceMV
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem NRR.NiceMV.ofObservable_zero_iff
    (f : C(X, ℝ)) (hbound : ∀ x, |f x| < 1)
    (x : X) (t : SignedInterval) :
    (NiceMV.ofObservable f hbound).Zero x t ↔ (t : ℝ) = f x := by sorry
