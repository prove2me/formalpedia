-- Prove2me | Theorems.hex_d4.hex_5d.Thm_Freiman_section14_s0009_records_2528_2560
-- name    : Freiman.section14_s0009_records_2528_2560
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T21:35:11.30726+00:00
-- url     : https://prove2.me/theorems/d45dc864-5435-4b4b-b951-42ae0fc97393
-- title:
--   Freiman.section14_s0009_records_2528_2560
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 2528).take 32, section14RecordValid section14Catalog 9 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0009_records_2528_2560 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 2528).take 32, section14RecordValid section14Catalog 9 r := by sorry
