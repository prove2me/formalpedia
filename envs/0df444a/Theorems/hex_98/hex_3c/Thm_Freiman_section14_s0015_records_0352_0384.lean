-- Prove2me | Theorems.hex_98.hex_3c.Thm_Freiman_section14_s0015_records_0352_0384
-- name    : Freiman.section14_s0015_records_0352_0384
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T17:50:08.861055+00:00
-- url     : https://prove2.me/theorems/983c0811-4e86-457a-ad23-ddc02b5cab31
-- title:
--   Freiman.section14_s0015_records_0352_0384
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (15 ∈ r.states))).drop 352).take 32, section14RecordValid section14Catalog 15 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0015_records_0352_0384 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (15 ∈ r.states))).drop 352).take 32, section14RecordValid section14Catalog 15 r := by sorry
