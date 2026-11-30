-- Prove2me | Theorems.hex_65.hex_09.Thm_Freiman_section14_s0002_records_1920_1952
-- name    : Freiman.section14_s0002_records_1920_1952
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T06:45:29.777761+00:00
-- url     : https://prove2.me/theorems/650935dc-a6a4-4961-b472-a2319c7429a6
-- title:
--   Freiman.section14_s0002_records_1920_1952
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 1920).take 32, section14RecordValid section14Catalog 2 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0002_records_1920_1952 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 1920).take 32, section14RecordValid section14Catalog 2 r := by sorry
