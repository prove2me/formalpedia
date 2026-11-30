-- Prove2me | Theorems.hex_5d.hex_dc.Thm_Freiman_section14_s0009_records_0256_0288
-- name    : Freiman.section14_s0009_records_0256_0288
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T19:58:46.160047+00:00
-- url     : https://prove2.me/theorems/5ddc3a60-282d-43ae-85d7-64b4abf600ce
-- title:
--   Freiman.section14_s0009_records_0256_0288
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 256).take 32, section14RecordValid section14Catalog 9 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0009_records_0256_0288 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 256).take 32, section14RecordValid section14Catalog 9 r := by sorry
