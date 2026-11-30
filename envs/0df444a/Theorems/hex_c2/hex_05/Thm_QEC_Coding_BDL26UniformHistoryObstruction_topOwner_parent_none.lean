-- Prove2me | Theorems.hex_c2.hex_05.Thm_QEC_Coding_BDL26UniformHistoryObstruction_topOwner_parent_none
-- name    : QEC.Coding.BDL26UniformHistoryObstruction.topOwner_parent_none
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T06:57:04.831172+00:00
-- url     : https://prove2.me/theorems/c20548ad-fe70-4d03-8983-106db2555f72
-- title:
--   BDL26 Uniform History Obstruction: top Owner parent none
-- statement:
--   The BDL26 Uniform History Obstruction construction uses the top Owner parent none property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/UniformWitness.lean#L266-L275
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/UniformWitness.lean#L266-L275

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

theorem QEC.Coding.BDL26UniformHistoryObstruction.topOwner_parent_none (S : OddScale) (j : Nat)
    (p : FamilyZ S (2 * j + 4) (TopIndex (2 * j + 4)))
    (hp : (upperSyndrome S j).val p ≠ 0) :
    parent S (2 * j + 3) (topOwner S j p) = none := by sorry
