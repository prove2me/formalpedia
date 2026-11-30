-- Prove2me | Theorems.hex_bc.hex_db.Thm_NRR_IndexedConvexPartition_toConvexPartition_hasEqualPerimeter
-- name    : NRR.IndexedConvexPartition.toConvexPartition_hasEqualPerimeter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:02:13.790693+00:00
-- url     : https://prove2.me/theorems/bcdbd5a4-698f-5f04-a1a3-ea56dcbe00ce
-- title:
--   Indexed Convex Partition: to Convex Partition has Equal Perimeter
-- statement:
--   Conversion to `ConvexPartition` preserves equal perimeter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/IndexedPartition.lean#L127-L132
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/IndexedPartition.lean#L127-L132

import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
import Definitions.hex_ad.hex_d1.Def_NRR_PrimeRefinement_IndexedPartition
set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.IndexedConvexPartition
variable {K L : Body} {ι κ : Type*}

theorem NRR.IndexedConvexPartition.toConvexPartition_hasEqualPerimeter
    [Fintype ι] (P : IndexedConvexPartition K ι)
    (hP : P.HasEqualPerimeter) :
    P.toConvexPartition.HasEqualPerimeter := by sorry
