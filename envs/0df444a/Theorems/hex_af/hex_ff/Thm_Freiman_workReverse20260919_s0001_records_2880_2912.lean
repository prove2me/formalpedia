-- Prove2me | Theorems.hex_af.hex_ff.Thm_Freiman_workReverse20260919_s0001_records_2880_2912
-- name    : Freiman.workReverse20260919_s0001_records_2880_2912
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T02:28:48.482974+00:00
-- url     : https://prove2.me/theorems/afffecfe-d91f-405a-be01-e4783455767d
-- title:
--   Freiman.workReverse20260919_s0001_records_2880_2912
-- statement:
--   Each selected original record is checked with an explicit original assignment, exact premise bounds, branch conditions and rectangle. The separately stated numerical witness hypothesis supplies precisely the missing numerical conjunct. All records in the indicated filtered catalogue slice are included.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (1 ∈ r.states))).drop 2880).take 32, section14RecordValid section14Catalog 1 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0001_records_2880_2912 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (1 ∈ r.states))).drop 2880).take 32, section14RecordValid section14Catalog 1 r := by sorry
