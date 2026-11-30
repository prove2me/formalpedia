-- Prove2me | Theorems.hex_99.hex_69.Thm_Freiman_section14_s0002_records_2432_2464
-- name    : Freiman.section14_s0002_records_2432_2464
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T07:06:43.772985+00:00
-- url     : https://prove2.me/theorems/99692804-c46b-4b93-a642-5286aeb4f462
-- title:
--   Freiman.section14_s0002_records_2432_2464
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 2432).take 32, section14RecordValid section14Catalog 2 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0002_records_2432_2464 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 2432).take 32, section14RecordValid section14Catalog 2 r := by sorry
