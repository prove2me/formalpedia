-- Prove2me | Theorems.hex_75.hex_55.Thm_CompanionTheory_D_gk_FinalFormK_cf_bound
-- name    : CompanionTheory.D.gk.FinalFormK.cf_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:14:03.028056+00:00
-- url     : https://prove2.me/theorems/75551836-e1aa-5d90-ae2a-3c5e650a3d87
-- title:
--   Final Form K: cf bound
-- statement:
--   The Final Form K construction uses the cf bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/OrbitDerivatives/EtaleClosedPointLiftsSimpleRootsMonic.lean#L252-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/OrbitDerivatives/EtaleClosedPointLiftsSimpleRootsMonic.lean#L252-L287

import Definitions.hex_eb.hex_25.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_HasDerivAtMatrixExpZero
import Definitions.hex_d6.hex_e1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_HaarBumpFunctions_PoulsenSmoothVectorsDense
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_5c.hex_c2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_EtaleClosedPointLiftsSimpleRootsMonic
import Theorems.hex_7f.hex_7d.Thm_CompanionTheory_D_gk_FinalFormK_Bdd_sum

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

theorem CompanionTheory.D.gk.FinalFormK.cf_bound {X : Obj k r} (hX : X.1.OK) {m : ℕ} (hD : Decay X.2 m) (hm : X.1.deg + (2 * r + k + 1) ^ 2 + 1 ≤ m)
    (c : X.1.ι) {w : X.2.R.H} (hw : w ∈ X.2.R.sm) :
    ∃ (C : ℝ) (Ws : List (List (Mx k r))), (∀ W ∈ Ws, LieWd k r W) ∧ ∀ (x : M X) (g : GM k r),
      ‖cf X c w x g‖ ≤ C * (Ws.map fun W => sn X W x).sum * B.gN g.mat ^ (-(((2 * r + k + 1) ^ 2 + 1 : ℕ) : ℝ)) := by sorry
