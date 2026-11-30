-- Prove2me | Theorems.hex_5e.hex_b3.Thm_QEC_Coding_BDL26RZPhysicalStarTransport_mem_physicalZStar
-- name    : QEC.Coding.BDL26RZPhysicalStarTransport.mem_physicalZStar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T06:17:30.526913+00:00
-- url     : https://prove2.me/theorems/5eb35f74-9b8b-4c88-83c4-dcdc2e356a3f
-- title:
--   BDL26 RZPhysical Star Transport: mem physical ZStar
-- statement:
--   The BDL26 RZPhysical Star Transport construction uses the mem physical ZStar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RZPhysicalStarTransport.lean#L33-L34
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RZPhysicalStarTransport.lean#L33-L34

import Definitions.hex_79.hex_de.Def_QEC_Coding_FiniteAlternatingConstruction_RZFiniteBlockTransport
import Definitions.hex_16.hex_64.Def_QEC_Coding_FiniteAlternatingConstruction_GraphQuantitativeBounds
import Definitions.hex_02.hex_0b.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_UniformWitness
import Mathlib.Tactic
import Definitions.hex_02.hex_fb.Def_QEC_Coding_FiniteAlternatingConstruction_RZPhysicalStarTransport
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RZPhysicalStarTransport
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26DecodingGraph BDL26IndexedDecoder BDL26RZLocalReplacement
open BDL26RZMap1CoordinateBridge BDL26ReplacementSupport BDL26ReplacementCochainMaps
open BDL26RZDecoderAdapter BDL26RZErrorPullback MultiscaleDecoder
open RZCoarseGraining RZCoarseGrainingData
open BDL26RZFiniteBlockTransport
open scoped Classical BigOperators

theorem QEC.Coding.BDL26RZPhysicalStarTransport.mem_physicalZStar (P : TannerSquarePresentation) (z : P.Z) (q : P.Q) :
    q ∈ physicalZStar P z ↔ P.qz q z=true := by sorry
