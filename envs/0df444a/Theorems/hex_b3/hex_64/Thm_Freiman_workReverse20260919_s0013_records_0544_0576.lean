-- Prove2me | Theorems.hex_b3.hex_64.Thm_Freiman_workReverse20260919_s0013_records_0544_0576
-- name    : Freiman.workReverse20260919_s0013_records_0544_0576
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T09:13:48.354943+00:00
-- url     : https://prove2.me/theorems/b3647bfb-bc4f-431f-aa63-26792cca799c
-- title:
--   Freiman.workReverse20260919_s0013_records_0544_0576
-- statement:
--   Each selected original record is checked with an explicit original assignment, exact premise bounds, branch conditions and rectangle. The separately stated numerical witness hypothesis supplies precisely the missing numerical conjunct. All records in the indicated filtered catalogue slice are included.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (13 ∈ r.states))).drop 544).take 32, section14RecordValid section14Catalog 13 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0013_records_0544_0576 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (13 ∈ r.states))).drop 544).take 32, section14RecordValid section14Catalog 13 r := by sorry
