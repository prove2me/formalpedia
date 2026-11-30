-- Prove2me | Theorems.hex_c1.hex_ce.Thm_QEC_Coding_BDL26CanonicalRootWitnessCounterexample_G_restrict_X
-- name    : QEC.Coding.BDL26CanonicalRootWitnessCounterexample.G_restrict_X
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T05:04:37.585378+00:00
-- url     : https://prove2.me/theorems/c1cef05a-1b28-409a-83e5-c2822e5f021d
-- title:
--   BDL26 Canonical Root Witness Counterexample: G restrict X
-- statement:
--   The assembled Q choice has no coordinate in any actual X correction fibre.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/CanonicalRootWitnessCounterexample.lean#L623-L640
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/CanonicalRootWitnessCounterexample.lean#L623-L640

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

theorem QEC.Coding.BDL26CanonicalRootWitnessCounterexample.G_restrict_X (S : OddScale) (x : (state S 2).presentation.X) :
    restrictWordLinear ((LX S).correctionRegion x) (G S) = 0 := by sorry
