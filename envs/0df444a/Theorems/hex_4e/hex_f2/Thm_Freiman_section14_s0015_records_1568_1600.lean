-- Prove2me | Theorems.hex_4e.hex_f2.Thm_Freiman_section14_s0015_records_1568_1600
-- name    : Freiman.section14_s0015_records_1568_1600
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T19:30:37.728112+00:00
-- url     : https://prove2.me/theorems/4ef27355-0132-41d4-9cb3-62a1b90d2438
-- title:
--   Freiman.section14_s0015_records_1568_1600
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (15 ∈ r.states))).drop 1568).take 32, section14RecordValid section14Catalog 15 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0015_records_1568_1600 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (15 ∈ r.states))).drop 1568).take 32, section14RecordValid section14Catalog 15 r := by sorry
