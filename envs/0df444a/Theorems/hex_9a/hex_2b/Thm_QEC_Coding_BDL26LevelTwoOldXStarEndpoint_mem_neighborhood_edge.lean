-- Prove2me | Theorems.hex_9a.hex_2b.Thm_QEC_Coding_BDL26LevelTwoOldXStarEndpoint_mem_neighborhood_edge
-- name    : QEC.Coding.BDL26LevelTwoOldXStarEndpoint.mem_neighborhood_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T16:31:16.605071+00:00
-- url     : https://prove2.me/theorems/9a2b4496-af59-42db-a4c1-9392a9a698bf
-- title:
--   BDL26 Level Two Old XStar Endpoint: mem neighborhood edge
-- statement:
--   The BDL26 Level Two Old XStar Endpoint construction uses the mem neighborhood edge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/LevelTwoOldXStarEndpoint.lean#L38-L42
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/LevelTwoOldXStarEndpoint.lean#L38-L42

import Definitions.hex_27.hex_73.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoDecoder
import Definitions.hex_3b.hex_c7.Def_QEC_Coding_FiniteAlternatingConstruction_RZPhysicalXStarTransport
import Mathlib.Tactic
import Definitions.hex_c7.hex_b1.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoOldXStarEndpoint
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LevelTwoOldXStarEndpoint
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26RXLocalReplacement BDL26RZLocalReplacement BDL26RZMap1CoordinateBridge
open BDL26ReplacementCochainMaps BDL26LevelTwoCode BDL26LevelTwoDistance
open BDL26LevelTwoDecoder BDL26DecodingGraph
open scoped Classical BigOperators

theorem QEC.Coding.BDL26LevelTwoOldXStarEndpoint.mem_neighborhood_edge (S : OddScale) (x y : BaseX)
    (e : DoubleCylinderEdge Seed y S) :
    Sum.inl ⟨y,e⟩ ∈ Neighborhood S x ↔ y=x := by sorry
