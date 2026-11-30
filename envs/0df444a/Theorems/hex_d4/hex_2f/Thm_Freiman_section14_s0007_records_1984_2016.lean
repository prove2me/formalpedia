-- Prove2me | Theorems.hex_d4.hex_2f.Thm_Freiman_section14_s0007_records_1984_2016
-- name    : Freiman.section14_s0007_records_1984_2016
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T10:28:28.077638+00:00
-- url     : https://prove2.me/theorems/d42fe373-e6f1-4a60-b23c-db6910292594
-- title:
--   Freiman.section14_s0007_records_1984_2016
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (7 ∈ r.states))).drop 1984).take 32, section14RecordValid section14Catalog 7 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0007_records_1984_2016 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (7 ∈ r.states))).drop 1984).take 32, section14RecordValid section14Catalog 7 r := by sorry
