-- Prove2me | Theorems.hex_79.hex_1e.Thm_GlobalTheory_DblTargetTheta_ruleFac_absE
-- name    : GlobalTheory.DblTargetTheta.ruleFac_absE
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T19:09:56.97283+00:00
-- url     : https://prove2.me/theorems/791e0f8e-d968-56be-8552-c06ddd3d5efd
-- title:
--   Dbl Target Theta: rule Fac abs E
-- statement:
--   The Dbl Target Theta construction uses the rule Fac abs E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaDiagonalSiegelParabolicRule.lean#L154-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaDiagonalSiegelParabolicRule.lean#L154-L160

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
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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

theorem GlobalTheory.DblTargetTheta.ruleFac_absE {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (χ : (AF F ⊗[F] E)ˣ →* Circle) (n : ℕ) {ρ : ℕ} (t : GL (Fin ρ) (AF F ⊗[F] E)) :
    GlobalTheory.DiagSiegel.ruleFac (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA σ) (GlobalTheory.WeilM.adeleClass F) χ n t =
      ((χ (Matrix.GeneralLinearGroup.det t) : Circle) : ℂ) *
        ((((absE F E (Matrix.GeneralLinearGroup.det t) : NNReal) : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by sorry
