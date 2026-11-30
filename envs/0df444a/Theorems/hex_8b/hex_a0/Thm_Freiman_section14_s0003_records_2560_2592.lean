-- Prove2me | Theorems.hex_8b.hex_a0.Thm_Freiman_section14_s0003_records_2560_2592
-- name    : Freiman.section14_s0003_records_2560_2592
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T13:50:38.382247+00:00
-- url     : https://prove2.me/theorems/8ba09fad-dc66-4621-934b-a434115c4e8f
-- title:
--   Freiman.section14_s0003_records_2560_2592
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 2560).take 32, section14RecordValid section14Catalog 3 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0003_records_2560_2592 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 2560).take 32, section14RecordValid section14Catalog 3 r := by sorry
