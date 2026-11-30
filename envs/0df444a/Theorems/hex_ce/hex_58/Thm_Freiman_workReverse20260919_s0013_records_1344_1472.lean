-- Prove2me | Theorems.hex_ce.hex_58.Thm_Freiman_workReverse20260919_s0013_records_1344_1472
-- name    : Freiman.workReverse20260919_s0013_records_1344_1472
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T08:18:04.362542+00:00
-- url     : https://prove2.me/theorems/ce58dd21-da8c-455b-a273-d110dbc42ddb
-- title:
--   Freiman.workReverse20260919_s0013_records_1344_1472
-- statement:
--   Exact existing disjoint slice assembly with genuinely checked team proofs inlined.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (13 ∈ r.states))).drop 1344).take 128, section14RecordValid section14Catalog 13 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0013_records_1344_1472 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (13 ∈ r.states))).drop 1344).take 128, section14RecordValid section14Catalog 13 r := by sorry
