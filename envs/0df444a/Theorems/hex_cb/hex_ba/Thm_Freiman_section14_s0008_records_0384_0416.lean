-- Prove2me | Theorems.hex_cb.hex_ba.Thm_Freiman_section14_s0008_records_0384_0416
-- name    : Freiman.section14_s0008_records_0384_0416
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T06:55:55.571375+00:00
-- url     : https://prove2.me/theorems/cbbae009-2ae7-4c39-a8da-2c37f73b14be
-- title:
--   Freiman.section14_s0008_records_0384_0416
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (8 ∈ r.states))).drop 384).take 32, section14RecordValid section14Catalog 8 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0008_records_0384_0416 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (8 ∈ r.states))).drop 384).take 32, section14RecordValid section14Catalog 8 r := by sorry
