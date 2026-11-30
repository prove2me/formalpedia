-- Prove2me | Theorems.hex_87.hex_cf.Thm_Freiman_section14_s0014_records_0896_0928
-- name    : Freiman.section14_s0014_records_0896_0928
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T01:44:44.941984+00:00
-- url     : https://prove2.me/theorems/87cfbe3e-de8e-4ae1-a978-f7468ffecd21
-- title:
--   Freiman.section14_s0014_records_0896_0928
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (14 ∈ r.states))).drop 896).take 32, section14RecordValid section14Catalog 14 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0014_records_0896_0928 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (14 ∈ r.states))).drop 896).take 32, section14RecordValid section14Catalog 14 r := by sorry
