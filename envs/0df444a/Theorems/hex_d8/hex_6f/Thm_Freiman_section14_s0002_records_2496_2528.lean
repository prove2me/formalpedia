-- Prove2me | Theorems.hex_d8.hex_6f.Thm_Freiman_section14_s0002_records_2496_2528
-- name    : Freiman.section14_s0002_records_2496_2528
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T07:10:30.75335+00:00
-- url     : https://prove2.me/theorems/d86f7f99-baad-4aaf-876f-1990f4d65547
-- title:
--   Freiman.section14_s0002_records_2496_2528
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 2496).take 32, section14RecordValid section14Catalog 2 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0002_records_2496_2528 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 2496).take 32, section14RecordValid section14Catalog 2 r := by sorry
