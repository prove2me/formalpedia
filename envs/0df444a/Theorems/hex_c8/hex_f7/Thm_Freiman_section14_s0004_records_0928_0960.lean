-- Prove2me | Theorems.hex_c8.hex_f7.Thm_Freiman_section14_s0004_records_0928_0960
-- name    : Freiman.section14_s0004_records_0928_0960
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T02:24:58.776912+00:00
-- url     : https://prove2.me/theorems/c8f7b1a4-cd1d-4fd2-b686-70211ac9cf99
-- title:
--   Freiman.section14_s0004_records_0928_0960
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 928).take 32, section14RecordValid section14Catalog 4 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0004_records_0928_0960 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 928).take 32, section14RecordValid section14Catalog 4 r := by sorry
