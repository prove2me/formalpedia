-- Prove2me | Theorems.hex_b6.hex_5b.Thm_Freiman_section14_s0004_records_0736_0768
-- name    : Freiman.section14_s0004_records_0736_0768
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T02:18:40.083959+00:00
-- url     : https://prove2.me/theorems/b65b5608-76fd-4b39-ae2a-e03c1e6cdb76
-- title:
--   Freiman.section14_s0004_records_0736_0768
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 736).take 32, section14RecordValid section14Catalog 4 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0004_records_0736_0768 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 736).take 32, section14RecordValid section14Catalog 4 r := by sorry
