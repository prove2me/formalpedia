-- Prove2me | Theorems.hex_90.hex_95.Thm_Freiman_workReverse20260919_s0013_records_2816_2901
-- name    : Freiman.workReverse20260919_s0013_records_2816_2901
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T08:26:40.473116+00:00
-- url     : https://prove2.me/theorems/90954550-66fa-4ff1-a578-528303d6db99
-- title:
--   Freiman.workReverse20260919_s0013_records_2816_2901
-- statement:
--   Exact existing disjoint slice assembly with genuinely checked team proofs inlined.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (13 ∈ r.states))).drop 2816).take 85, section14RecordValid section14Catalog 13 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0013_records_2816_2901 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (13 ∈ r.states))).drop 2816).take 85, section14RecordValid section14Catalog 13 r := by sorry
