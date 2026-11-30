-- Prove2me | Theorems.hex_b1.hex_ab.Thm_Freiman_workReverse20260919_s0006_records_1888_1920
-- name    : Freiman.workReverse20260919_s0006_records_1888_1920
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T08:21:49.600954+00:00
-- url     : https://prove2.me/theorems/b1ab3676-d479-4133-b6d1-5358087ea6af
-- title:
--   Freiman.workReverse20260919_s0006_records_1888_1920
-- statement:
--   Each selected original record is checked with an explicit original assignment, exact premise bounds, branch conditions and rectangle. The separately stated numerical witness hypothesis supplies precisely the missing numerical conjunct. All records in the indicated filtered catalogue slice are included.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (6 ∈ r.states))).drop 1888).take 32, section14RecordValid section14Catalog 6 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0006_records_1888_1920 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (6 ∈ r.states))).drop 1888).take 32, section14RecordValid section14Catalog 6 r := by sorry
