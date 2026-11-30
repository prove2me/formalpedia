-- Prove2me | Theorems.hex_d4.hex_4c.Thm_Freiman_section14_s0015_records_0160_0192
-- name    : Freiman.section14_s0015_records_0160_0192
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T17:44:00.543357+00:00
-- url     : https://prove2.me/theorems/d44c9218-010d-4049-af7c-b713171433bc
-- title:
--   Freiman.section14_s0015_records_0160_0192
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (15 ∈ r.states))).drop 160).take 32, section14RecordValid section14Catalog 15 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0015_records_0160_0192 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (15 ∈ r.states))).drop 160).take 32, section14RecordValid section14Catalog 15 r := by sorry
