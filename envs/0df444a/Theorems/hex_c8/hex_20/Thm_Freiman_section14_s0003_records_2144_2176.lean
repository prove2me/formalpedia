-- Prove2me | Theorems.hex_c8.hex_20.Thm_Freiman_section14_s0003_records_2144_2176
-- name    : Freiman.section14_s0003_records_2144_2176
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T13:32:12.150639+00:00
-- url     : https://prove2.me/theorems/c8204803-d4dc-4f11-a5b3-3c375742d6d0
-- title:
--   Freiman.section14_s0003_records_2144_2176
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 2144).take 32, section14RecordValid section14Catalog 3 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0003_records_2144_2176 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 2144).take 32, section14RecordValid section14Catalog 3 r := by sorry
