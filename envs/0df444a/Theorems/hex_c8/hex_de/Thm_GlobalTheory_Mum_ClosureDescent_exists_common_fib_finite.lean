-- Prove2me | Theorems.hex_c8.hex_de.Thm_GlobalTheory_Mum_ClosureDescent_exists_common_fib_finite
-- name    : GlobalTheory.Mum.ClosureDescent.exists_common_fib_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:26:29.233251+00:00
-- url     : https://prove2.me/theorems/c8de6c2a-e4b1-5a84-a3d6-a647493959c5
-- title:
--   Closure Descent: exists common fib finite
-- statement:
--   The Closure Descent construction uses the exists common fib finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisedTraitDescentFiniteExt.lean#L316-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisedTraitDescentFiniteExt.lean#L316-L331

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniTrait
import Definitions.hex_01.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationDataPullbackInjectiveLocalHom
import Definitions.hex_91.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSemiAbelianUniformisationOfFiniteExtTrans
import Definitions.hex_7e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullDegUniqueAndComp
import Definitions.hex_d9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonPullbackFractionFieldFiniteLocalExt
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPrimitiveRootUnitOnIff
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_60.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescOfPoints
import Definitions.hex_8c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionOfDimOneNormal
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_5f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedTraitDescentFiniteExt
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.ClosureDescent
open GlobalTheory.ThetaDescent

theorem GlobalTheory.Mum.ClosureDescent.exists_common_fib_finite {K L Ω : Type} [Field K] [Field L] [Field Ω] (β : L →+* Ω) (hβ : β.IsIntegral)
    (j : K →+* Ω) {s₀ : Finset Ω} (hs₀ : ∀ x, j x ∈ gen β s₀) {A : PolAV (Sp K)} {A' : PolAV (Sp L)} {B : PolAV (Sp Ω)}
    {b : B.A.left ⟶ A.A.left} {b' : B.A.left ⟶ A'.A.left} (hb : Fib B A j b) (hb' : Fib B A' β b') :
    ∃ (M : Type) (_ : Field M) (i : L →+* M) (k : K →+* M) (m : M →+* Ω) (C : PolAV (Sp M)) (c : C.A.left ⟶ A.A.left)
      (c' : C.A.left ⟶ A'.A.left), i.Finite ∧ (∀ x, m (i x) = β x) ∧ (∀ x, m (k x) = j x) ∧ Fib C A k c ∧ Fib C A' i c' := by sorry
