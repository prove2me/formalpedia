-- Prove2me | Theorems.hex_d6.hex_bd.Thm_Freiman_section14_s0004_records_1472_1504
-- name    : Freiman.section14_s0004_records_1472_1504
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T02:43:19.928003+00:00
-- url     : https://prove2.me/theorems/d6bd2307-b607-4d72-aa98-5a6d6b7eebf8
-- title:
--   Freiman.section14_s0004_records_1472_1504
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 1472).take 32, section14RecordValid section14Catalog 4 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0004_records_1472_1504 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 1472).take 32, section14RecordValid section14Catalog 4 r := by sorry
