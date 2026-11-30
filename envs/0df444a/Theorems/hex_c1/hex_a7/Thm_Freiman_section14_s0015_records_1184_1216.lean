-- Prove2me | Theorems.hex_c1.hex_a7.Thm_Freiman_section14_s0015_records_1184_1216
-- name    : Freiman.section14_s0015_records_1184_1216
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T19:18:32.458046+00:00
-- url     : https://prove2.me/theorems/c1a78460-9646-4672-8d59-338f820e373f
-- title:
--   Freiman.section14_s0015_records_1184_1216
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (15 ∈ r.states))).drop 1184).take 32, section14RecordValid section14Catalog 15 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0015_records_1184_1216 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (15 ∈ r.states))).drop 1184).take 32, section14RecordValid section14Catalog 15 r := by sorry
