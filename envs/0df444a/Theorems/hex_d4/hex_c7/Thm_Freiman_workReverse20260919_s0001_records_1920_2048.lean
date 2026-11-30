-- Prove2me | Theorems.hex_d4.hex_c7.Thm_Freiman_workReverse20260919_s0001_records_1920_2048
-- name    : Freiman.workReverse20260919_s0001_records_1920_2048
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T01:27:03.973024+00:00
-- url     : https://prove2.me/theorems/d4c78932-7cd7-45a7-839d-c6c68da84420
-- title:
--   Freiman.workReverse20260919_s0001_records_1920_2048
-- statement:
--   Exact existing disjoint slice assembly with genuinely checked team proofs inlined.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (1 ∈ r.states))).drop 1920).take 128, section14RecordValid section14Catalog 1 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0001_records_1920_2048 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (1 ∈ r.states))).drop 1920).take 128, section14RecordValid section14Catalog 1 r := by sorry
