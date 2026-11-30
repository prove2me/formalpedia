-- Prove2me | Theorems.hex_79.hex_0c.Thm_Freiman_section14_s0003_records_2272_2304
-- name    : Freiman.section14_s0003_records_2272_2304
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T13:38:03.811731+00:00
-- url     : https://prove2.me/theorems/790c0f28-7675-460a-90dd-986e38e8b653
-- title:
--   Freiman.section14_s0003_records_2272_2304
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 2272).take 32, section14RecordValid section14Catalog 3 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0003_records_2272_2304 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 2272).take 32, section14RecordValid section14Catalog 3 r := by sorry
