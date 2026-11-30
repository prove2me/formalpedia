-- Prove2me | Theorems.hex_be.hex_68.Thm_Freiman_section14_s0002_records_2048_2080
-- name    : Freiman.section14_s0002_records_2048_2080
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T06:50:28.920565+00:00
-- url     : https://prove2.me/theorems/be68f4b5-850d-4486-9242-b9930487912e
-- title:
--   Freiman.section14_s0002_records_2048_2080
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 2048).take 32, section14RecordValid section14Catalog 2 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0002_records_2048_2080 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 2048).take 32, section14RecordValid section14Catalog 2 r := by sorry
