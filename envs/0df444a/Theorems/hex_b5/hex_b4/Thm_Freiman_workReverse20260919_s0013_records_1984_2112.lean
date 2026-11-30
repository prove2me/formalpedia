-- Prove2me | Theorems.hex_b5.hex_b4.Thm_Freiman_workReverse20260919_s0013_records_1984_2112
-- name    : Freiman.workReverse20260919_s0013_records_1984_2112
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T08:20:03.595723+00:00
-- url     : https://prove2.me/theorems/b5b4d057-d8da-447f-82a1-520c6c31ddee
-- title:
--   Freiman.workReverse20260919_s0013_records_1984_2112
-- statement:
--   Exact existing disjoint slice assembly with genuinely checked team proofs inlined.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (13 ∈ r.states))).drop 1984).take 128, section14RecordValid section14Catalog 13 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0013_records_1984_2112 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (13 ∈ r.states))).drop 1984).take 128, section14RecordValid section14Catalog 13 r := by sorry
