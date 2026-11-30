-- Prove2me | Theorems.hex_af.hex_fb.Thm_Freiman_section14_s0007_records_2112_2144
-- name    : Freiman.section14_s0007_records_2112_2144
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T10:32:17.433392+00:00
-- url     : https://prove2.me/theorems/affb942a-e2b2-4ae3-ad2b-9e64cdf96285
-- title:
--   Freiman.section14_s0007_records_2112_2144
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (7 ∈ r.states))).drop 2112).take 32, section14RecordValid section14Catalog 7 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0007_records_2112_2144 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (7 ∈ r.states))).drop 2112).take 32, section14RecordValid section14Catalog 7 r := by sorry
