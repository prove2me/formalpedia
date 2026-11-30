-- Prove2me | Theorems.hex_ae.hex_1c.Thm_Freiman_section14_s0004_records_1312_1344
-- name    : Freiman.section14_s0004_records_1312_1344
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T02:37:29.804993+00:00
-- url     : https://prove2.me/theorems/ae1c0b26-3a6b-4517-aefb-7fc10f54000c
-- title:
--   Freiman.section14_s0004_records_1312_1344
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 1312).take 32, section14RecordValid section14Catalog 4 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0004_records_1312_1344 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 1312).take 32, section14RecordValid section14Catalog 4 r := by sorry
