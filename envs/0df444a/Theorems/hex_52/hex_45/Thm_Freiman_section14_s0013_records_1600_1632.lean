-- Prove2me | Theorems.hex_52.hex_45.Thm_Freiman_section14_s0013_records_1600_1632
-- name    : Freiman.section14_s0013_records_1600_1632
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T12:27:28.013888+00:00
-- url     : https://prove2.me/theorems/5245a061-ebe4-4b12-a460-60d774897bc3
-- title:
--   Freiman.section14_s0013_records_1600_1632
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (13 ∈ r.states))).drop 1600).take 32, section14RecordValid section14Catalog 13 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0013_records_1600_1632 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (13 ∈ r.states))).drop 1600).take 32, section14RecordValid section14Catalog 13 r := by sorry
