-- Prove2me | Theorems.hex_9a.hex_79.Thm_Freiman_section14_s0007_records_2080_2112
-- name    : Freiman.section14_s0007_records_2080_2112
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T10:31:27.441786+00:00
-- url     : https://prove2.me/theorems/9a79db25-3b2e-471b-a9ad-5aa2d6da9860
-- title:
--   Freiman.section14_s0007_records_2080_2112
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (7 ∈ r.states))).drop 2080).take 32, section14RecordValid section14Catalog 7 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0007_records_2080_2112 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (7 ∈ r.states))).drop 2080).take 32, section14RecordValid section14Catalog 7 r := by sorry
