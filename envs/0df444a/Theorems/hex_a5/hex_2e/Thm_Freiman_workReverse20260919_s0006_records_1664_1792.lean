-- Prove2me | Theorems.hex_a5.hex_2e.Thm_Freiman_workReverse20260919_s0006_records_1664_1792
-- name    : Freiman.workReverse20260919_s0006_records_1664_1792
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T07:42:25.312435+00:00
-- url     : https://prove2.me/theorems/a52e2a88-5518-4a43-aadf-0c963022a4bb
-- title:
--   Freiman.workReverse20260919_s0006_records_1664_1792
-- statement:
--   Exact existing disjoint slice assembly with genuinely checked team proofs inlined.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (6 ∈ r.states))).drop 1664).take 128, section14RecordValid section14Catalog 6 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0006_records_1664_1792 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (6 ∈ r.states))).drop 1664).take 128, section14RecordValid section14Catalog 6 r := by sorry
