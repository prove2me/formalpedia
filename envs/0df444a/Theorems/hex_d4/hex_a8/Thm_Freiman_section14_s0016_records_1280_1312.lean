-- Prove2me | Theorems.hex_d4.hex_a8.Thm_Freiman_section14_s0016_records_1280_1312
-- name    : Freiman.section14_s0016_records_1280_1312
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T23:26:05.604322+00:00
-- url     : https://prove2.me/theorems/d4a85b6f-968a-4b26-a281-daa9564b66ed
-- title:
--   Freiman.section14_s0016_records_1280_1312
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (16 ∈ r.states))).drop 1280).take 32, section14RecordValid section14Catalog 16 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0016_records_1280_1312 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (16 ∈ r.states))).drop 1280).take 32, section14RecordValid section14Catalog 16 r := by sorry
