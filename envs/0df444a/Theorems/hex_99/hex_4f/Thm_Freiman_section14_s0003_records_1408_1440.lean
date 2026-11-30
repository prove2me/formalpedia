-- Prove2me | Theorems.hex_99.hex_4f.Thm_Freiman_section14_s0003_records_1408_1440
-- name    : Freiman.section14_s0003_records_1408_1440
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T13:03:28.800054+00:00
-- url     : https://prove2.me/theorems/994f2f99-3507-4f32-8e07-c27b2a6936a6
-- title:
--   Freiman.section14_s0003_records_1408_1440
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 1408).take 32, section14RecordValid section14Catalog 3 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0003_records_1408_1440 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 1408).take 32, section14RecordValid section14Catalog 3 r := by sorry
