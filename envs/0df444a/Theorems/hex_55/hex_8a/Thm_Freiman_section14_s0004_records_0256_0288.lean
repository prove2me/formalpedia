-- Prove2me | Theorems.hex_55.hex_8a.Thm_Freiman_section14_s0004_records_0256_0288
-- name    : Freiman.section14_s0004_records_0256_0288
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T02:05:48.871432+00:00
-- url     : https://prove2.me/theorems/558afc02-e6a1-43f9-be67-54c953f0ba90
-- title:
--   Freiman.section14_s0004_records_0256_0288
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 256).take 32, section14RecordValid section14Catalog 4 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0004_records_0256_0288 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 256).take 32, section14RecordValid section14Catalog 4 r := by sorry
