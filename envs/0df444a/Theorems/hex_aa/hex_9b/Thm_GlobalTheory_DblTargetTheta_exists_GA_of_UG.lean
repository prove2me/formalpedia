-- Prove2me | Theorems.hex_aa.hex_9b.Thm_GlobalTheory_DblTargetTheta_exists_GA_of_UG
-- name    : GlobalTheory.DblTargetTheta.exists_GA_of_UG
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:15:14.059085+00:00
-- url     : https://prove2.me/theorems/aa9bae4c-8b02-54e0-ad5f-41a204637c68
-- title:
--   Dbl Target Theta: exists GA of UG
-- statement:
--   The Dbl Target Theta construction uses the exists GA of UG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaDiagonalSiegelParabolicRule.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaDiagonalSiegelParabolicRule.lean#L32-L38

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_cb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUgReindex
import Definitions.hex_80.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDblCoordDblD
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagInt
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilSectionDegeneratePrincipalSeriesLaw
import Definitions.hex_83.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedModelFormulasWittTarget
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_7b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaFunctionThetaTransformRationalDarboux
import Definitions.hex_a0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagonalSiegelParabolicRule
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.DblTargetTheta
open MeasureTheory Formalism.IndefR.Datum GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw
variable {D : D7}

theorem GlobalTheory.DblTargetTheta.exists_GA_of_UG (V : HSp D)
    (p : GlobalTheory.WeilM.UG (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA D.sp.cm.sig) (incM D.host.F V.gramᵀ)) :
    ∃ h : GA D V, mt V h = p.1.1 := by sorry
