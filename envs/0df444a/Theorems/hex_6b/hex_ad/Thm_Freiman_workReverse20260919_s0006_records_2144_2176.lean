-- Prove2me | Theorems.hex_6b.hex_ad.Thm_Freiman_workReverse20260919_s0006_records_2144_2176
-- name    : Freiman.workReverse20260919_s0006_records_2144_2176
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T08:31:24.890616+00:00
-- url     : https://prove2.me/theorems/6badf746-19b3-495a-946c-11a07b1512ba
-- title:
--   Freiman.workReverse20260919_s0006_records_2144_2176
-- statement:
--   Each selected original record is checked with an explicit original assignment, exact premise bounds, branch conditions and rectangle. The separately stated numerical witness hypothesis supplies precisely the missing numerical conjunct. All records in the indicated filtered catalogue slice are included.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (6 ∈ r.states))).drop 2144).take 32, section14RecordValid section14Catalog 6 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0006_records_2144_2176 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (6 ∈ r.states))).drop 2144).take 32, section14RecordValid section14Catalog 6 r := by sorry
