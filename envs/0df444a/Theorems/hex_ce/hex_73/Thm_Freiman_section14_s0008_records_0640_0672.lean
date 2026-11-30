-- Prove2me | Theorems.hex_ce.hex_73.Thm_Freiman_section14_s0008_records_0640_0672
-- name    : Freiman.section14_s0008_records_0640_0672
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T07:04:25.107639+00:00
-- url     : https://prove2.me/theorems/ce736986-7c1f-46fd-a570-5cd2543d19fe
-- title:
--   Freiman.section14_s0008_records_0640_0672
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (8 ∈ r.states))).drop 640).take 32, section14RecordValid section14Catalog 8 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0008_records_0640_0672 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (8 ∈ r.states))).drop 640).take 32, section14RecordValid section14Catalog 8 r := by sorry
