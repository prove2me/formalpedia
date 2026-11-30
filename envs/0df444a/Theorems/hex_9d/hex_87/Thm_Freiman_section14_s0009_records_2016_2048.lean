-- Prove2me | Theorems.hex_9d.hex_87.Thm_Freiman_section14_s0009_records_2016_2048
-- name    : Freiman.section14_s0009_records_2016_2048
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T21:11:54.661221+00:00
-- url     : https://prove2.me/theorems/9d87293d-8f19-47d2-bc8f-b7f980bd1170
-- title:
--   Freiman.section14_s0009_records_2016_2048
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 2016).take 32, section14RecordValid section14Catalog 9 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0009_records_2016_2048 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 2016).take 32, section14RecordValid section14Catalog 9 r := by sorry
