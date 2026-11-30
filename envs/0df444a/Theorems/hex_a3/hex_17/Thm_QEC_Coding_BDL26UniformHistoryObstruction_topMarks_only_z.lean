-- Prove2me | Theorems.hex_a3.hex_17.Thm_QEC_Coding_BDL26UniformHistoryObstruction_topMarks_only_z
-- name    : QEC.Coding.BDL26UniformHistoryObstruction.topMarks_only_z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T06:43:10.442823+00:00
-- url     : https://prove2.me/theorems/a317df24-839f-491e-9a92-077c6b3654ea
-- title:
--   BDL26 Uniform History Obstruction: top Marks only z
-- statement:
--   The BDL26 Uniform History Obstruction construction uses the top Marks only z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/UniformWitness.lean#L288-L297
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/UniformWitness.lean#L288-L297

import Definitions.hex_3e.hex_cb.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_HistoryWitness
import Definitions.hex_a2.hex_f0.Def_QEC_Coding_FiniteAlternatingConstruction_BoundedValenceSuccessors
import Definitions.hex_02.hex_0b.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_UniformWitness
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26UniformHistoryObstruction
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26OwnerIncidenceMasks
open BDL26OwnerParentObstruction BDL26ReplacementSupport BDL26TannerLocalRegularity
open BDL26RXLocalReplacement BDL26RZLocalReplacement
open BDL26RZMap1CoordinateBridge BDL26ReplacementCochainMaps
open BDL26XLocalRadialParity BDL26XLocalConnectingWeight
open MultiscaleDecoder
open scoped Classical

theorem QEC.Coding.BDL26UniformHistoryObstruction.topMarks_only_z (S : OddScale) (j : Nat)
    (v : Vertex (state S (2 * j + 3)).presentation) (hv : v ∈ topMarks S j) :
    ∃ z, v = Vertex.z z := by sorry
