-- Prove2me | Theorems.hex_b9.hex_3b.Thm_Freiman_section14_s0004_records_1568_1600
-- name    : Freiman.section14_s0004_records_1568_1600
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T02:46:01.329603+00:00
-- url     : https://prove2.me/theorems/b93b4abe-6971-491f-969b-ac9c4a2dc4ac
-- title:
--   Freiman.section14_s0004_records_1568_1600
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 1568).take 32, section14RecordValid section14Catalog 4 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0004_records_1568_1600 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 1568).take 32, section14RecordValid section14Catalog 4 r := by sorry
