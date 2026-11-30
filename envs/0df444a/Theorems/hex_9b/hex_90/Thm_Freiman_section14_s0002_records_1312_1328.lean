-- Prove2me | Theorems.hex_9b.hex_90.Thm_Freiman_section14_s0002_records_1312_1328
-- name    : Freiman.section14_s0002_records_1312_1328
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T06:24:44.465498+00:00
-- url     : https://prove2.me/theorems/9b90e6f0-d56b-491f-8f34-1306aa30d604
-- title:
--   Freiman.section14_s0002_records_1312_1328
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 1312).take 16, section14RecordValid section14Catalog 2 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0002_records_1312_1328 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 1312).take 16, section14RecordValid section14Catalog 2 r := by sorry
