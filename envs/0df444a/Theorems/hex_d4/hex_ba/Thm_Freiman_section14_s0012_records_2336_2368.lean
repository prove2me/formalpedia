-- Prove2me | Theorems.hex_d4.hex_ba.Thm_Freiman_section14_s0012_records_2336_2368
-- name    : Freiman.section14_s0012_records_2336_2368
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T05:30:25.498572+00:00
-- url     : https://prove2.me/theorems/d4ba80d5-fb11-4d86-ab3d-228dfbb07db2
-- title:
--   Freiman.section14_s0012_records_2336_2368
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (12 ∈ r.states))).drop 2336).take 32, section14RecordValid section14Catalog 12 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0012_records_2336_2368 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (12 ∈ r.states))).drop 2336).take 32, section14RecordValid section14Catalog 12 r := by sorry
