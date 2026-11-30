-- Prove2me | Theorems.hex_8f.hex_78.Thm_Freiman_section14_s0014_records_0544_0576
-- name    : Freiman.section14_s0014_records_0544_0576
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T01:31:54.578315+00:00
-- url     : https://prove2.me/theorems/8f78a923-298c-45a9-ac89-8829ccbcd41e
-- title:
--   Freiman.section14_s0014_records_0544_0576
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (14 ∈ r.states))).drop 544).take 32, section14RecordValid section14Catalog 14 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0014_records_0544_0576 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (14 ∈ r.states))).drop 544).take 32, section14RecordValid section14Catalog 14 r := by sorry
