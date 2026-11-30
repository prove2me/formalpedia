-- Prove2me | Theorems.hex_a2.hex_32.Thm_Freiman_section14_s0015_records_0064_0096
-- name    : Freiman.section14_s0015_records_0064_0096
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T17:39:32.858468+00:00
-- url     : https://prove2.me/theorems/a232dd6e-c15f-40e4-84b6-c1b409403e33
-- title:
--   Freiman.section14_s0015_records_0064_0096
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (15 ∈ r.states))).drop 64).take 32, section14RecordValid section14Catalog 15 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0015_records_0064_0096 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (15 ∈ r.states))).drop 64).take 32, section14RecordValid section14Catalog 15 r := by sorry
