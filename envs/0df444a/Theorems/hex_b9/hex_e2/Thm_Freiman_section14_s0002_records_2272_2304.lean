-- Prove2me | Theorems.hex_b9.hex_e2.Thm_Freiman_section14_s0002_records_2272_2304
-- name    : Freiman.section14_s0002_records_2272_2304
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T07:00:34.865447+00:00
-- url     : https://prove2.me/theorems/b9e2889e-ab60-486e-9a2c-367568bda387
-- title:
--   Freiman.section14_s0002_records_2272_2304
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 2272).take 32, section14RecordValid section14Catalog 2 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0002_records_2272_2304 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 2272).take 32, section14RecordValid section14Catalog 2 r := by sorry
