-- Prove2me | Theorems.hex_80.hex_a9.Thm_Freiman_section14_s0014_records_1216_1248
-- name    : Freiman.section14_s0014_records_1216_1248
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T01:58:45.92828+00:00
-- url     : https://prove2.me/theorems/80a9934a-579f-4bc3-80d9-4de2b24a4ce5
-- title:
--   Freiman.section14_s0014_records_1216_1248
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (14 ∈ r.states))).drop 1216).take 32, section14RecordValid section14Catalog 14 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0014_records_1216_1248 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (14 ∈ r.states))).drop 1216).take 32, section14RecordValid section14Catalog 14 r := by sorry
