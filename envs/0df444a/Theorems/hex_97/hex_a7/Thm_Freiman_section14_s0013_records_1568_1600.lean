-- Prove2me | Theorems.hex_97.hex_a7.Thm_Freiman_section14_s0013_records_1568_1600
-- name    : Freiman.section14_s0013_records_1568_1600
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T12:24:28.259154+00:00
-- url     : https://prove2.me/theorems/97a74ea4-fd40-4b38-be51-ac82401fdbec
-- title:
--   Freiman.section14_s0013_records_1568_1600
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (13 ∈ r.states))).drop 1568).take 32, section14RecordValid section14Catalog 13 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0013_records_1568_1600 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (13 ∈ r.states))).drop 1568).take 32, section14RecordValid section14Catalog 13 r := by sorry
