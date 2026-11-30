-- Prove2me | Theorems.hex_bb.hex_6d.Thm_Freiman_section14_s0012_records_1344_1376
-- name    : Freiman.section14_s0012_records_1344_1376
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T04:53:49.801522+00:00
-- url     : https://prove2.me/theorems/bb6d69d7-5c77-442e-a65d-e366751197f1
-- title:
--   Freiman.section14_s0012_records_1344_1376
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (12 ∈ r.states))).drop 1344).take 32, section14RecordValid section14Catalog 12 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0012_records_1344_1376 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (12 ∈ r.states))).drop 1344).take 32, section14RecordValid section14Catalog 12 r := by sorry
