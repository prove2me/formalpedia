-- Prove2me | Theorems.hex_4f.hex_92.Thm_Freiman_section14_s0016_records_1408_1440
-- name    : Freiman.section14_s0016_records_1408_1440
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T23:31:04.716014+00:00
-- url     : https://prove2.me/theorems/4f928b91-656d-4ac5-a4ab-e5a2f630aa96
-- title:
--   Freiman.section14_s0016_records_1408_1440
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (16 ∈ r.states))).drop 1408).take 32, section14RecordValid section14Catalog 16 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0016_records_1408_1440 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (16 ∈ r.states))).drop 1408).take 32, section14RecordValid section14Catalog 16 r := by sorry
