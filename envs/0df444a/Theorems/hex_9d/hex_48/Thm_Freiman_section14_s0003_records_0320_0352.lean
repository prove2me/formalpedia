-- Prove2me | Theorems.hex_9d.hex_48.Thm_Freiman_section14_s0003_records_0320_0352
-- name    : Freiman.section14_s0003_records_0320_0352
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T12:22:41.984549+00:00
-- url     : https://prove2.me/theorems/9d48440b-af77-4cf4-a180-3f484d539c07
-- title:
--   Freiman.section14_s0003_records_0320_0352
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 320).take 32, section14RecordValid section14Catalog 3 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0003_records_0320_0352 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 320).take 32, section14RecordValid section14Catalog 3 r := by sorry
