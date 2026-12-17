-- Prove2me | Theorems.hex_a8.hex_91.Thm_GlobalTheory_BcUnique_DdcTrace_ddc_extTrace
-- name    : GlobalTheory.BcUnique.DdcTrace.ddc_extTrace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:21:04.73249+00:00
-- url     : https://prove2.me/theorems/a8915d2f-22cd-5306-9d27-1bd58b64c2e5
-- title:
--   Ddc Trace: ddc ext Trace
-- statement:
--   The Ddc Trace construction uses the ddc ext Trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcBottChernForm.lean#L136-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcBottChernForm.lean#L136-L156

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_77.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcExtensionTraceChernForms
import Definitions.hex_69.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientCurvatureStatement
import Definitions.hex_93.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqOfLocalEq
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcOfValuesEq
import Definitions.hex_39.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernAtOneEq
import Definitions.hex_01.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfValuesMulOfValues
import Definitions.hex_ef.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnExtTrace
import Definitions.hex_b1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernAtTwoEq
import Definitions.hex_dd.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCastMulCoeffCharpolyRev
import Definitions.hex_72.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcBottChernForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.BcUnique GlobalTheory.BcUnique.DdcTrace
open GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms GlobalTheory.SecForm

theorem GlobalTheory.BcUnique.DdcTrace.ddc_extTrace {n : ℕ} {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l] {U : Set (V n)}
    {H : V n → Matrix (m ⊕ l) (m ⊕ l) ℂ} (hP : IsPosFrame U H) {z : V n} (hz : z ∈ U) :
    kappa • delAt (dbarAt fun v => (ofValues (extTrace H v) : Alt n)) z =
      ((-(chernAt (gramS H) z 2 + chernAt (gramS H) z 1 * chernAt (gramQ H) z 1 + chernAt (gramQ H) z 2 -
        chernAt H z 2) : Ev n) : Alt n) := by sorry
