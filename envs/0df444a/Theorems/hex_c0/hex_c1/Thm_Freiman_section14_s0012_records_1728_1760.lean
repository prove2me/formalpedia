-- Prove2me | Theorems.hex_c0.hex_c1.Thm_Freiman_section14_s0012_records_1728_1760
-- name    : Freiman.section14_s0012_records_1728_1760
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T05:07:27.639987+00:00
-- url     : https://prove2.me/theorems/c0c1a173-73c6-487c-a806-f7226d5f5546
-- title:
--   Freiman.section14_s0012_records_1728_1760
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (12 ∈ r.states))).drop 1728).take 32, section14RecordValid section14Catalog 12 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0012_records_1728_1760 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (12 ∈ r.states))).drop 1728).take 32, section14RecordValid section14Catalog 12 r := by sorry
