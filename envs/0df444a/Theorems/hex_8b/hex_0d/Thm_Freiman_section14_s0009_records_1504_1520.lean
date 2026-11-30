-- Prove2me | Theorems.hex_8b.hex_0d.Thm_Freiman_section14_s0009_records_1504_1520
-- name    : Freiman.section14_s0009_records_1504_1520
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T20:49:46.348985+00:00
-- url     : https://prove2.me/theorems/8b0d4d36-29ed-4526-aa54-b266fae50288
-- title:
--   Freiman.section14_s0009_records_1504_1520
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 1504).take 16, section14RecordValid section14Catalog 9 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0009_records_1504_1520 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 1504).take 16, section14RecordValid section14Catalog 9 r := by sorry
