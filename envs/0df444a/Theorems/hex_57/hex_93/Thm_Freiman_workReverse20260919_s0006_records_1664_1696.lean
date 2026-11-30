-- Prove2me | Theorems.hex_57.hex_93.Thm_Freiman_workReverse20260919_s0006_records_1664_1696
-- name    : Freiman.workReverse20260919_s0006_records_1664_1696
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T08:19:05.486994+00:00
-- url     : https://prove2.me/theorems/5793f553-4c1e-4b42-acf7-a01715e9e8a6
-- title:
--   Freiman.workReverse20260919_s0006_records_1664_1696
-- statement:
--   Each selected original record is checked with an explicit original assignment, exact premise bounds, branch conditions and rectangle. The separately stated numerical witness hypothesis supplies precisely the missing numerical conjunct. All records in the indicated filtered catalogue slice are included.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (6 ∈ r.states))).drop 1664).take 32, section14RecordValid section14Catalog 6 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0006_records_1664_1696 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (6 ∈ r.states))).drop 1664).take 32, section14RecordValid section14Catalog 6 r := by sorry
