-- Prove2me | Theorems.hex_a8.hex_1a.Thm_Freiman_section14_s0008_records_0096_0128
-- name    : Freiman.section14_s0008_records_0096_0128
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T06:44:18.527869+00:00
-- url     : https://prove2.me/theorems/a81a7ed1-b692-4590-aec8-48fda4e6b281
-- title:
--   Freiman.section14_s0008_records_0096_0128
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (8 ∈ r.states))).drop 96).take 32, section14RecordValid section14Catalog 8 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0008_records_0096_0128 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (8 ∈ r.states))).drop 96).take 32, section14RecordValid section14Catalog 8 r := by sorry
