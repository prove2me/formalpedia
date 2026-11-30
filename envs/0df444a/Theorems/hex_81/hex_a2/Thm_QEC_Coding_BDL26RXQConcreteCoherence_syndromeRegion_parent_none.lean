-- Prove2me | Theorems.hex_81.hex_a2.Thm_QEC_Coding_BDL26RXQConcreteCoherence_syndromeRegion_parent_none
-- name    : QEC.Coding.BDL26RXQConcreteCoherence.syndromeRegion_parent_none
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T08:00:28.536314+00:00
-- url     : https://prove2.me/theorems/81a295b5-3c6c-4282-954a-55e1abcf0846
-- title:
--   BDL26 RXQConcrete Coherence: syndrome Region parent none
-- statement:
--   Q-leaf syndrome edges are positive-dimensional, hence unparented.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/RXQConcreteCoherence.lean#L122-L134
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/RXQConcreteCoherence.lean#L122-L134

import Definitions.hex_cb.hex_ac.Def_QEC_Coding_FiniteAlternatingConstruction_RXQBlockTransport
import Definitions.hex_5d.hex_ff.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_RXQConcreteCoherence
import Theorems.hex_14.hex_b2.Thm_QEC_Coding_BDL26RZMap1CoordinateBridge_tannerCoboundary1_canonicalBasis_apply
attribute [local simp] QEC.Coding.BDL26RZMap1CoordinateBridge.tannerCoboundary1_canonicalBasis_apply


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXQConcreteCoherence
open MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData (cqComponentTotal)
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26DecodingGraph BDL26IndexedDecoder BDL26AlternatingCochain
open BDL26ReplacementSupport BDL26ReplacementCochainMaps BDL26RXDecoderAdapter
open BDL26RZMap1CoordinateBridge
  (tannerCoboundary0 tannerCoboundary1 tannerCoboundary1_canonicalBasis_apply)
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth)

theorem QEC.Coding.BDL26RXQConcreteCoherence.syndromeRegion_parent_none (h : i.val%2=0)
    (q : (state S i.val).presentation.Q) (p : FamilyZ S depth i.succ)
    (hp : p ∈ (rxLq S depth i h).syndromeRegion q) :
    parent S (i.val+1) (Vertex.z p)=none := by sorry
