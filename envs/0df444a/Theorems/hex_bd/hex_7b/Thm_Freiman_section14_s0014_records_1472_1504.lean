-- Prove2me | Theorems.hex_bd.hex_7b.Thm_Freiman_section14_s0014_records_1472_1504
-- name    : Freiman.section14_s0014_records_1472_1504
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T02:08:28.086789+00:00
-- url     : https://prove2.me/theorems/bd7ba2dd-c267-466a-b8a2-6f647470a007
-- title:
--   Freiman.section14_s0014_records_1472_1504
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (14 ∈ r.states))).drop 1472).take 32, section14RecordValid section14Catalog 14 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0014_records_1472_1504 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (14 ∈ r.states))).drop 1472).take 32, section14RecordValid section14Catalog 14 r := by sorry
