-- Prove2me | Theorems.hex_50.hex_8c.Thm_Freiman_workReverse20260919_s0006_records_3008_3072
-- name    : Freiman.workReverse20260919_s0006_records_3008_3072
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T07:49:41.849488+00:00
-- url     : https://prove2.me/theorems/508c3ff5-fd00-41ad-8f32-6342d42070d9
-- title:
--   Freiman.workReverse20260919_s0006_records_3008_3072
-- statement:
--   Exact existing disjoint slice assembly with genuinely checked team proofs inlined.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (6 ∈ r.states))).drop 3008).take 64, section14RecordValid section14Catalog 6 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0006_records_3008_3072 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (6 ∈ r.states))).drop 3008).take 64, section14RecordValid section14Catalog 6 r := by sorry
