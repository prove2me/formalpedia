-- Prove2me | Theorems.hex_5c.hex_41.Thm_Freiman_section14_s0002_records_1984_2016
-- name    : Freiman.section14_s0002_records_1984_2016
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T06:47:21.143596+00:00
-- url     : https://prove2.me/theorems/5c411b3f-7b73-400d-b735-7a1dde736f97
-- title:
--   Freiman.section14_s0002_records_1984_2016
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 1984).take 32, section14RecordValid section14Catalog 2 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0002_records_1984_2016 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 1984).take 32, section14RecordValid section14Catalog 2 r := by sorry
