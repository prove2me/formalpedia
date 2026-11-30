-- Prove2me | Theorems.hex_59.hex_58.Thm_Freiman_section14_s0011_records_0096_0160
-- name    : Freiman.section14_s0011_records_0096_0160
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T12:18:23.184635+00:00
-- url     : https://prove2.me/theorems/59580cc7-8272-4ee2-a0b0-3493dd9c0ea3
-- title:
--   Freiman.section14_s0011_records_0096_0160
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (11 ∈ r.states))).drop 96).take 64, section14RecordValid section14Catalog 11 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0011_records_0096_0160 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (11 ∈ r.states))).drop 96).take 64, section14RecordValid section14Catalog 11 r := by sorry
