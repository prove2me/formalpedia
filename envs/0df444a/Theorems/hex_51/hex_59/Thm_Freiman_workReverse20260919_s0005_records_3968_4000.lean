-- Prove2me | Theorems.hex_51.hex_59.Thm_Freiman_workReverse20260919_s0005_records_3968_4000
-- name    : Freiman.workReverse20260919_s0005_records_3968_4000
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T08:02:57.218726+00:00
-- url     : https://prove2.me/theorems/5159d384-bc04-4f2e-95b5-d728f65ba781
-- title:
--   Freiman.workReverse20260919_s0005_records_3968_4000
-- statement:
--   Each selected original record is checked with an explicit original assignment, exact premise bounds, branch conditions and rectangle. The separately stated numerical witness hypothesis supplies precisely the missing numerical conjunct. All records in the indicated filtered catalogue slice are included.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (5 ∈ r.states))).drop 3968).take 32, section14RecordValid section14Catalog 5 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0005_records_3968_4000 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (5 ∈ r.states))).drop 3968).take 32, section14RecordValid section14Catalog 5 r := by sorry
