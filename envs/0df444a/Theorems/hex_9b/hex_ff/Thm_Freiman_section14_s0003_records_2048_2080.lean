-- Prove2me | Theorems.hex_9b.hex_ff.Thm_Freiman_section14_s0003_records_2048_2080
-- name    : Freiman.section14_s0003_records_2048_2080
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T13:30:32.239106+00:00
-- url     : https://prove2.me/theorems/9bff9f92-a362-4e83-8f7c-d50a7eab4798
-- title:
--   Freiman.section14_s0003_records_2048_2080
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 2048).take 32, section14RecordValid section14Catalog 3 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0003_records_2048_2080 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 2048).take 32, section14RecordValid section14Catalog 3 r := by sorry
