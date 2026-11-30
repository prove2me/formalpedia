-- Prove2me | Theorems.hex_b3.hex_67.Thm_NRR_perimeterNiceMV_zero_iff
-- name    : NRR.perimeterNiceMV_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:56:59.959344+00:00
-- url     : https://prove2.me/theorems/b36735c5-9958-5f0e-bec0-741a1d267470
-- title:
--   NRR: perimeter Nice MV zero iff
-- statement:
--   The NRR construction uses the perimeter Nice MV zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/PerimeterObservable.lean#L88-L92
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/PerimeterObservable.lean#L88-L92

import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
import Definitions.hex_2e.hex_ab.Def_NRR_Multivalued_PerimeterObservable
set_option autoImplicit true
open NRR.Geometry
open NRR
variable {K : Geometry.ConvexBody Plane} {A : ℝ}

theorem NRR.perimeterNiceMV_zero_iff
    (hA : 0 < A) (C : BodySpace K A) (t : SignedInterval) :
    (perimeterNiceMV K A hA).Zero C t ↔
      (t : ℝ) = normalizedPerimeter K A hA C := by sorry
