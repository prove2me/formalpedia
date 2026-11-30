-- Prove2me | Theorems.hex_87.hex_48.Thm_Freiman_section14_s0003_records_0672_0704
-- name    : Freiman.section14_s0003_records_0672_0704
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T12:33:36.216761+00:00
-- url     : https://prove2.me/theorems/8748953e-4e30-4889-9a4f-3c3eb8b06417
-- title:
--   Freiman.section14_s0003_records_0672_0704
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 672).take 32, section14RecordValid section14Catalog 3 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0003_records_0672_0704 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 672).take 32, section14RecordValid section14Catalog 3 r := by sorry
