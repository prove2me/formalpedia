-- Prove2me | Theorems.hex_9f.hex_1c.Thm_Freiman_section14_s0004_records_1024_1056
-- name    : Freiman.section14_s0004_records_1024_1056
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T02:27:54.951245+00:00
-- url     : https://prove2.me/theorems/9f1c3117-42c9-4555-9e4f-fbf8c4c5c4ca
-- title:
--   Freiman.section14_s0004_records_1024_1056
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 1024).take 32, section14RecordValid section14Catalog 4 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0004_records_1024_1056 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 1024).take 32, section14RecordValid section14Catalog 4 r := by sorry
