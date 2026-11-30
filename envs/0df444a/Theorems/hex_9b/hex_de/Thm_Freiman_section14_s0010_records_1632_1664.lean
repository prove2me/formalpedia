-- Prove2me | Theorems.hex_9b.hex_de.Thm_Freiman_section14_s0010_records_1632_1664
-- name    : Freiman.section14_s0010_records_1632_1664
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T17:15:28.557894+00:00
-- url     : https://prove2.me/theorems/9bde70bb-a4cc-4c31-9928-a5d8aa4428cd
-- title:
--   Freiman.section14_s0010_records_1632_1664
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (10 ∈ r.states))).drop 1632).take 32, section14RecordValid section14Catalog 10 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0010_records_1632_1664 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (10 ∈ r.states))).drop 1632).take 32, section14RecordValid section14Catalog 10 r := by sorry
