-- Prove2me | Theorems.hex_ae.hex_17.Thm_Freiman_workReverse20260919_s0006_records_2880_2944
-- name    : Freiman.workReverse20260919_s0006_records_2880_2944
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T07:49:17.105118+00:00
-- url     : https://prove2.me/theorems/ae170ebb-e27f-4fc1-9c90-4e975cc2a3aa
-- title:
--   Freiman.workReverse20260919_s0006_records_2880_2944
-- statement:
--   Exact existing disjoint slice assembly with genuinely checked team proofs inlined.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (6 ∈ r.states))).drop 2880).take 64, section14RecordValid section14Catalog 6 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0006_records_2880_2944 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (6 ∈ r.states))).drop 2880).take 64, section14RecordValid section14Catalog 6 r := by sorry
