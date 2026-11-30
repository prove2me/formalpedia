-- Prove2me | Theorems.hex_56.hex_8a.Thm_Freiman_section14_s0009_records_2752_2784
-- name    : Freiman.section14_s0009_records_2752_2784
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T21:46:37.454983+00:00
-- url     : https://prove2.me/theorems/568a473e-9d42-494f-b693-900619879f90
-- title:
--   Freiman.section14_s0009_records_2752_2784
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 2752).take 32, section14RecordValid section14Catalog 9 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0009_records_2752_2784 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 2752).take 32, section14RecordValid section14Catalog 9 r := by sorry
