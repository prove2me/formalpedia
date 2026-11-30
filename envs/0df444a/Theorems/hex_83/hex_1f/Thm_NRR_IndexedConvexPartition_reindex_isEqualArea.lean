-- Prove2me | Theorems.hex_83.hex_1f.Thm_NRR_IndexedConvexPartition_reindex_isEqualArea
-- name    : NRR.IndexedConvexPartition.reindex_isEqualArea
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:02:13.50259+00:00
-- url     : https://prove2.me/theorems/831fc66e-9359-59f5-b275-1adcd71b9ba9
-- title:
--   Indexed Convex Partition: reindex is Equal Area
-- statement:
--   Equal area is preserved by reindexing.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/IndexedPartition.lean#L103-L108
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/IndexedPartition.lean#L103-L108

import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
import Definitions.hex_ad.hex_d1.Def_NRR_PrimeRefinement_IndexedPartition
set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.IndexedConvexPartition
variable {K L : Body} {ι κ : Type*}

theorem NRR.IndexedConvexPartition.reindex_isEqualArea
    (P : IndexedConvexPartition K ι) (e : κ ≃ ι)
    (hP : P.IsEqualArea) :
    (P.reindex e).IsEqualArea := by sorry
