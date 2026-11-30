-- Prove2me | Theorems.hex_5c.hex_fa.Thm_HsVirial_hardSphereForkMemberEdge_eq
-- name    : HsVirial.hardSphereForkMemberEdge_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:49:55.639301+00:00
-- url     : https://prove2.me/theorems/5cfac694-223d-59ad-825b-43bbe5cb4621
-- title:
--   Hs Virial: hard Sphere Fork Member Edge eq
-- statement:
--   The Hs Virial construction uses the hard Sphere Fork Member Edge eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L85-L89
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L85-L89

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereForkMemberEdge_eq {k : Nat}
    (f : HardSphereForkTriple k) (j : Fin 2) :
    hardSphereForkMemberEdge f j =
      s(f.1, hardSphereForkMemberVertex f j) := by sorry
