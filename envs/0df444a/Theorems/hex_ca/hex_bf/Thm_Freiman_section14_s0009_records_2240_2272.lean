-- Prove2me | Theorems.hex_ca.hex_bf.Thm_Freiman_section14_s0009_records_2240_2272
-- name    : Freiman.section14_s0009_records_2240_2272
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T21:21:07.286981+00:00
-- url     : https://prove2.me/theorems/cabf2835-3e8a-443d-b2c7-0d918fe2405a
-- title:
--   Freiman.section14_s0009_records_2240_2272
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 2240).take 32, section14RecordValid section14Catalog 9 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0009_records_2240_2272 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 2240).take 32, section14RecordValid section14Catalog 9 r := by sorry
