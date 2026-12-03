-- Prove2me | Theorems.hex_d1.hex_e8.Thm_CompanionTheory_D_gk_FinalFormK_exists_pr
-- name    : CompanionTheory.D.gk.FinalFormK.exists_pr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:32:01.95812+00:00
-- url     : https://prove2.me/theorems/d1e8d3a7-2d9d-4e24-ad6a-14ed69638fa6
-- title:
--   Final Form K: exists pr
-- statement:
--   The Final Form K construction uses the exists pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/OrbitDerivatives/EtaleClosedPointLiftsSimpleRootsMonic.lean#L298-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/OrbitDerivatives/EtaleClosedPointLiftsSimpleRootsMonic.lean#L298-L340

import Definitions.hex_eb.hex_25.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_HasDerivAtMatrixExpZero
import Definitions.hex_d6.hex_e1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_HaarBumpFunctions_PoulsenSmoothVectorsDense
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_5c.hex_c2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_EtaleClosedPointLiftsSimpleRootsMonic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.FinalFormK
open PI CompanionTheory.D.Upq.ModEx CompanionTheory.D.Upq.Sm CompanionTheory.D.gk.Poul CompanionTheory.Zuck BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (InLieHpk)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem CompanionTheory.D.gk.FinalFormK.exists_pr [(haar : Measure (GM k r)).IsInvInvariant] {X : Obj k r} (hX : X.1.OK) {m : ℕ} (hD : Decay X.2 m)
    (hm : X.1.deg + (2 * r + k + 1) ^ 2 + 1 ≤ m) (T : URep k r) (c : X.1.ι) {w : X.2.R.H} (hw : w ∈ X.2.R.sm)
    (y : T.R.H) : (∀ x, Integrable (cf X c w x) haar) ∧ ∃ p, IsHom X (one T) p ∧ ∀ x y',
      ⟪y', (p x () : T.R.H)⟫_ℂ = ∫ g : GM k r, cf X c w x g * ⟪y', T.R.σ g.mat y⟫_ℂ ∂haar := by sorry
