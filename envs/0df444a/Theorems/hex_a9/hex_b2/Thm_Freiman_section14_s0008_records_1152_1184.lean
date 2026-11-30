-- Prove2me | Theorems.hex_a9.hex_b2.Thm_Freiman_section14_s0008_records_1152_1184
-- name    : Freiman.section14_s0008_records_1152_1184
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T07:19:32.07478+00:00
-- url     : https://prove2.me/theorems/a9b2e68f-c025-4d83-b85c-ade580502e68
-- title:
--   Freiman.section14_s0008_records_1152_1184
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (8 ∈ r.states))).drop 1152).take 32, section14RecordValid section14Catalog 8 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0008_records_1152_1184 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (8 ∈ r.states))).drop 1152).take 32, section14RecordValid section14Catalog 8 r := by sorry
