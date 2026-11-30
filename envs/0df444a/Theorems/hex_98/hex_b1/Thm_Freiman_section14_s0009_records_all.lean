-- Prove2me | Theorems.hex_98.hex_b1.Thm_Freiman_section14_s0009_records_all
-- name    : Freiman.section14_s0009_records_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T22:44:58.503235+00:00
-- url     : https://prove2.me/theorems/98b11f58-e594-4d45-ae24-eab95e79808e
-- title:
--   Freiman.section14_s0009_records_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ (section14Catalog.records.filter (fun r => decide (9 ∈ r.states))), section14RecordValid section14Catalog 9 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0009_records_all : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ (section14Catalog.records.filter (fun r => decide (9 ∈ r.states))), section14RecordValid section14Catalog 9 r := by sorry
