-- Prove2me | Theorems.hex_a3.hex_b8.Thm_GlobalTheory_BcUnique_DdcTrace_two_mul_coeff_two
-- name    : GlobalTheory.BcUnique.DdcTrace.two_mul_coeff_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:22:09.573605+00:00
-- url     : https://prove2.me/theorems/a3b8a8a1-cdbb-54f4-b12e-91326988715e
-- title:
--   Ddc Trace: two mul coeff two
-- statement:
--   The Ddc Trace construction uses the two mul coeff two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcBottChernForm.lean#L80-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcBottChernForm.lean#L80-L104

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
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
variable {M : Type} [TopologicalSpace M] {n r s : ℕ} {A : HolAtlas M n}

theorem GlobalTheory.BcUnique.DdcTrace.two_mul_coeff_two {R : Type} [CommRing R] {q : Type} [Fintype q] [DecidableEq q] (F : Matrix q q R) :
    2 * (Matrix.charpolyRev (-F)).coeff 2 = ∑ a, ∑ b, (F a a * F b b - F a b * F b a) := by sorry
