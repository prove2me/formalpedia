-- Prove2me | Theorems.hex_b3.hex_f0.Thm_Freiman_section14_s0003_records_0736_0768
-- name    : Freiman.section14_s0003_records_0736_0768
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T12:36:22.251021+00:00
-- url     : https://prove2.me/theorems/b3f021a1-d6e0-49e1-8b83-56c8d0a53ae1
-- title:
--   Freiman.section14_s0003_records_0736_0768
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 736).take 32, section14RecordValid section14Catalog 3 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0003_records_0736_0768 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 736).take 32, section14RecordValid section14Catalog 3 r := by sorry
