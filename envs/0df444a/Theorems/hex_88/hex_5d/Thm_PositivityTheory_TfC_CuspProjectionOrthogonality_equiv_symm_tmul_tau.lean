-- Prove2me | Theorems.hex_88.hex_5d.Thm_PositivityTheory_TfC_CuspProjectionOrthogonality_equiv_symm_tmul_tau
-- name    : PositivityTheory.TfC.CuspProjectionOrthogonality.equiv_symm_tmul_tau
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T01:43:08.033599+00:00
-- url     : https://prove2.me/theorems/885db316-c57e-5930-9005-819468ccd7cf
-- title:
--   Cusp Projection Orthogonality: equiv symm tmul tau
-- statement:
--   The Cusp Projection Orthogonality construction uses the equiv symm tmul tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CuspidalAdmissibility/CuspProjectionOrthogonality.lean#L100-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CuspidalAdmissibility/CuspProjectionOrthogonality.lean#L100-L117

import Definitions.hex_27.hex_ad.Def_GroundTheory_AutomorphicForms_L2LocalComponents
import Definitions.hex_36.hex_75.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevelGroups
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_79.hex_01.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Smooth
import Definitions.hex_12.hex_51.Def_Development_WeilBound_CuspidalAdmissibility_OccLocSpan
import Definitions.hex_d8.hex_d5.Def_Development_WeilBound_CuspidalAdmissibility_CuspProjectionOrthogonality
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory PositivityTheory.TfC PositivityTheory.TfC.CuspProjectionOrthogonality
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
  (P : CuspidalAutomorphicRepresentation K n) (D : AdelicDecomposition P.toModule)
variable {P}

theorem PositivityTheory.TfC.CuspProjectionOrthogonality.equiv_symm_tmul_tau (h : AdelicGLn.FiniteAdelicGL K n) (a : D.toDecomposition.W₁)
    (b : D.toDecomposition.W₂) :
    D.toDecomposition.equiv.toLinearEquiv.symm (a ⊗ₜ D.toDecomposition.π₂ h b) =
      P.toModule.τ h (D.toDecomposition.equiv.toLinearEquiv.symm (a ⊗ₜ b)) := by sorry
