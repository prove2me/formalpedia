-- Prove2me | Theorems.hex_69.hex_8d.Thm_Freiman_section14_s0003_records_0576_0608
-- name    : Freiman.section14_s0003_records_0576_0608
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T12:31:19.559085+00:00
-- url     : https://prove2.me/theorems/698d7258-edde-4236-8bc9-76f4140b5fa3
-- title:
--   Freiman.section14_s0003_records_0576_0608
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 576).take 32, section14RecordValid section14Catalog 3 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0003_records_0576_0608 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 576).take 32, section14RecordValid section14Catalog 3 r := by sorry
