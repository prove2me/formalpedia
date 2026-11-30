-- Prove2me | Theorems.hex_79.hex_2f.Thm_Freiman_section14_s0002_records_0064_0096
-- name    : Freiman.section14_s0002_records_0064_0096
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T05:50:25.694983+00:00
-- url     : https://prove2.me/theorems/792f10c0-25ef-4cf3-b4ec-583c25712545
-- title:
--   Freiman.section14_s0002_records_0064_0096
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 64).take 32, section14RecordValid section14Catalog 2 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0002_records_0064_0096 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 64).take 32, section14RecordValid section14Catalog 2 r := by sorry
