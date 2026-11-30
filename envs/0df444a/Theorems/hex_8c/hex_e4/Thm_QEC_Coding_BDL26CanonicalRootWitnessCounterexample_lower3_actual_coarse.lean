-- Prove2me | Theorems.hex_8c.hex_e4.Thm_QEC_Coding_BDL26CanonicalRootWitnessCounterexample_lower3_actual_coarse
-- name    : QEC.Coding.BDL26CanonicalRootWitnessCounterexample.lower3_actual_coarse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T06:10:32.509348+00:00
-- url     : https://prove2.me/theorems/8ce47a5e-35b3-498b-a8cf-a80ea7e6ae18
-- title:
--   BDL26 Canonical Root Witness Counterexample: lower3 actual coarse
-- statement:
--   The BDL26 Canonical Root Witness Counterexample construction uses the lower3 actual coarse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/CanonicalRootWitnessCounterexample.lean#L744-L755
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/CanonicalRootWitnessCounterexample.lean#L744-L755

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

theorem QEC.Coding.BDL26CanonicalRootWitnessCounterexample.lower3_actual_coarse (S : OddScale) :
    (rxStepOutput S 4 (2 : StepIndex 4) (by decide) (lower3 S)).coarse = gamma2 S := by sorry
