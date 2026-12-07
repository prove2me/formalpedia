-- Prove2me | Theorems.hex_4e.hex_db.Thm_GlobalTheory_CuspHS_isHilbertSchmidt_RcuspOp
-- name    : GlobalTheory.CuspHS.isHilbertSchmidt_RcuspOp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T21:06:55.062475+00:00
-- url     : https://prove2.me/theorems/4edbc75c-9de3-5838-86b3-d9ecfa732cfa
-- title:
--   Cusp HS: is Hilbert Schmidt Rcusp Op
-- statement:
--   The Cusp HS construction uses the is Hilbert Schmidt Rcusp Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CuspDiscreteDecompositionOfDecay.lean#L68-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CuspDiscreteDecompositionOfDecay.lean#L68-L82

import Mathlib
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_10.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousIntegralInvMulOfLocallyIntegrable
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_b1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcGASmoothAndRderMem
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousSetIntegralConstTermOn
import Definitions.hex_37.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsHilbertSchmidtOfAePointwiseBoundedLpTwoStatement
import Definitions.hex_b2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConvolutionRightInvariantOpenStatement
import Definitions.hex_f7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConvolutionPreservesCuspidalStatement
import Definitions.hex_aa.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContDiffRightConvolutionAlongOneParameterProductStatement
import Definitions.hex_e5.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RightDerivativeRightConvolutionEqTestFunctionStatement
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NcardRationalPointsInTranslateLeHeightPowStatement
import Definitions.hex_66.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormRightConvolutionLeAdelicHeightPowStatement
import Definitions.hex_1a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspDiscreteDecompositionOfDecay
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta MeasureTheory Set Filter NumberField
open scoped Topology ContDiff TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CuspHS
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.Cusp GlobalTheory.Orb
variable {D : D7} {V : HSp D} {μ : Measure (GA D V)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

theorem GlobalTheory.CuspHS.isHilbertSchmidt_RcuspOp (hP : GlobalTheory.Published.CuspDecayBound) {f : GA D V → ℂ} (hf : f ∈ CcGA V) :
    IsHilbertSchmidt (RcuspOp V μ f) := by sorry
