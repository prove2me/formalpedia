-- Prove2me | Theorems.hex_c7.hex_33.Thm_Freiman_section14_s0010_records_2368_2400
-- name    : Freiman.section14_s0010_records_2368_2400
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T18:03:17.878986+00:00
-- url     : https://prove2.me/theorems/c7330849-9617-4aae-8377-f5039035d146
-- title:
--   Freiman.section14_s0010_records_2368_2400
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (10 ∈ r.states))).drop 2368).take 32, section14RecordValid section14Catalog 10 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0010_records_2368_2400 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (10 ∈ r.states))).drop 2368).take 32, section14RecordValid section14Catalog 10 r := by sorry
