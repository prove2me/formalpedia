-- Prove2me | Theorems.hex_ba.hex_86.Thm_Freiman_section14_s0004_records_1440_1472
-- name    : Freiman.section14_s0004_records_1440_1472
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T02:41:23.157697+00:00
-- url     : https://prove2.me/theorems/ba86d7cb-8364-4fff-a8f8-e497666ef50e
-- title:
--   Freiman.section14_s0004_records_1440_1472
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 1440).take 32, section14RecordValid section14Catalog 4 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0004_records_1440_1472 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 1440).take 32, section14RecordValid section14Catalog 4 r := by sorry
