-- Prove2me | Theorems.hex_88.hex_2a.Thm_Freiman_section14_s0016_records_1088_1120
-- name    : Freiman.section14_s0016_records_1088_1120
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T23:18:10.529798+00:00
-- url     : https://prove2.me/theorems/882ad489-287b-4a26-8241-2699c3de2775
-- title:
--   Freiman.section14_s0016_records_1088_1120
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (16 ∈ r.states))).drop 1088).take 32, section14RecordValid section14Catalog 16 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0016_records_1088_1120 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (16 ∈ r.states))).drop 1088).take 32, section14RecordValid section14Catalog 16 r := by sorry
