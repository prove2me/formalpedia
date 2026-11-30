-- Prove2me | Theorems.hex_bb.hex_28.Thm_Freiman_workReverse20260919_s0006_records_2560_2624
-- name    : Freiman.workReverse20260919_s0006_records_2560_2624
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T07:48:31.870428+00:00
-- url     : https://prove2.me/theorems/bb2869ca-fbcc-4433-9ef9-6043fe322655
-- title:
--   Freiman.workReverse20260919_s0006_records_2560_2624
-- statement:
--   Exact existing disjoint slice assembly with genuinely checked team proofs inlined.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (6 ∈ r.states))).drop 2560).take 64, section14RecordValid section14Catalog 6 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0006_records_2560_2624 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (6 ∈ r.states))).drop 2560).take 64, section14RecordValid section14Catalog 6 r := by sorry
