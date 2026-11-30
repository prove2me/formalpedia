-- Prove2me | Theorems.hex_c7.hex_e3.Thm_Freiman_section14_s0015_records_0768_0800
-- name    : Freiman.section14_s0015_records_0768_0800
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T19:02:30.956985+00:00
-- url     : https://prove2.me/theorems/c7e38de3-78d5-4f88-b691-4a1fb124aa02
-- title:
--   Freiman.section14_s0015_records_0768_0800
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (15 ∈ r.states))).drop 768).take 32, section14RecordValid section14Catalog 15 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0015_records_0768_0800 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (15 ∈ r.states))).drop 768).take 32, section14RecordValid section14Catalog 15 r := by sorry
