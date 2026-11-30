-- Prove2me | Theorems.hex_a5.hex_d3.Thm_Freiman_section14_s0002_records_0768_0800
-- name    : Freiman.section14_s0002_records_0768_0800
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T06:07:11.527431+00:00
-- url     : https://prove2.me/theorems/a5d34b88-ed44-4de3-becb-0aba34a01af3
-- title:
--   Freiman.section14_s0002_records_0768_0800
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 768).take 32, section14RecordValid section14Catalog 2 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0002_records_0768_0800 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 768).take 32, section14RecordValid section14Catalog 2 r := by sorry
