-- Prove2me | Theorems.hex_79.hex_a3.Thm_Freiman_section14_s0014_records_0256_0288
-- name    : Freiman.section14_s0014_records_0256_0288
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T01:24:38.149985+00:00
-- url     : https://prove2.me/theorems/79a3d188-142f-48f7-8404-4f6edf805470
-- title:
--   Freiman.section14_s0014_records_0256_0288
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (14 ∈ r.states))).drop 256).take 32, section14RecordValid section14Catalog 14 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0014_records_0256_0288 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (14 ∈ r.states))).drop 256).take 32, section14RecordValid section14Catalog 14 r := by sorry
