-- Prove2me | Theorems.hex_4e.hex_18.Thm_NRR_IndexedConvexPartition_castBody_hasEqualPerimeter
-- name    : NRR.IndexedConvexPartition.castBody_hasEqualPerimeter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:29.078335+00:00
-- url     : https://prove2.me/theorems/4e18d1e4-355c-55c0-ade0-0e2e349b7d02
-- title:
--   Indexed Convex Partition: cast Body has Equal Perimeter
-- statement:
--   Equal perimeter is invariant under changing only the ambient body by equality.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/IndexedPartition.lean#L68-L72
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/IndexedPartition.lean#L68-L72

import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
import Definitions.hex_ad.hex_d1.Def_NRR_PrimeRefinement_IndexedPartition
set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.IndexedConvexPartition
variable {K L : Body} {ι κ : Type*}

theorem NRR.IndexedConvexPartition.castBody_hasEqualPerimeter
    (h : K = L) (P : IndexedConvexPartition K ι) :
    (P.castBody h).HasEqualPerimeter ↔ P.HasEqualPerimeter := by sorry
