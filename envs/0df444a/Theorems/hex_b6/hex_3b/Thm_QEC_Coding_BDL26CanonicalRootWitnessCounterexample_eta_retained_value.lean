-- Prove2me | Theorems.hex_b6.hex_3b.Thm_QEC_Coding_BDL26CanonicalRootWitnessCounterexample_eta_retained_value
-- name    : QEC.Coding.BDL26CanonicalRootWitnessCounterexample.eta_retained_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T06:19:21.931211+00:00
-- url     : https://prove2.me/theorems/b63b606f-2071-4ee1-b161-1ee5547e1847
-- title:
--   BDL26 Canonical Root Witness Counterexample: eta retained value
-- statement:
--   The BDL26 Canonical Root Witness Counterexample construction uses the eta retained value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/CanonicalRootWitnessCounterexample.lean#L1759-L1776
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/CanonicalRootWitnessCounterexample.lean#L1759-L1776

import Definitions.hex_65.hex_47.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalHistoryMarks
import Definitions.hex_44.hex_1b.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_UniformIsolation
import Definitions.hex_44.hex_51.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalRootWitnessCounterexample
set_option autoImplicit false
attribute [local irreducible] QEC.Coding.BDL26CanonicalHistoryMarks.rootComponent
open QEC QEC.Coding QEC.Coding.BDL26CanonicalRootWitnessCounterexample
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26TannerLocalRegularity BDL26RZLocalReplacement
open BDL26RXDecoderAdapter BDL26RZDecoderAdapter BDL26ReplacementSupport
open BDL26OwnerIncidenceMasks MultiscaleDecoder
open RXCoarseGraining RXCoarseGrainingData
open scoped Classical BigOperators
noncomputable section
open BDL26RZMap1CoordinateBridge BDL26ReplacementCochainMaps
open BDL26RXLocalReplacement BDL26RXStagedRestriction

theorem QEC.Coding.BDL26CanonicalRootWitnessCounterexample.eta_retained_value (S : OddScale) (b : Fin 2) :
    eta S ((A S).induced.zPairEquiv (r2 S,b)).val =
      (lower3 S).val ((A S).induced.zPairEquiv (r2 S,b)).val := by sorry
