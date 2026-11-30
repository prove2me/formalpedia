-- Prove2me | Theorems.hex_60.hex_8c.Thm_Freiman_section14_s0004_records_1600_1632
-- name    : Freiman.section14_s0004_records_1600_1632
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T02:47:15.995919+00:00
-- url     : https://prove2.me/theorems/608cd911-3732-4520-bc36-5afc36d2cbe9
-- title:
--   Freiman.section14_s0004_records_1600_1632
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 1600).take 32, section14RecordValid section14Catalog 4 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0004_records_1600_1632 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 1600).take 32, section14RecordValid section14Catalog 4 r := by sorry
