-- Prove2me | Theorems.hex_ce.hex_66.Thm_GlobalTheory_PsiSign_pull_val
-- name    : GlobalTheory.PsiSign.pull_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:21:47.450221+00:00
-- url     : https://prove2.me/theorems/ce66b48c-3c23-5b0a-b5b2-e250f85f92dd
-- title:
--   Psi Sign: pull val
-- statement:
--   The Psi Sign construction uses the pull val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiEqTauOfBundlePrimitiveForEndomorphism.lean#L113-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiEqTauOfBundlePrimitiveForEndomorphism.lean#L113-L157

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_2d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescalePsiW0
import Definitions.hex_6f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiFunctionEqThetaOfPrimitiveLineBundle
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_2d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FrameSqEqOfSymmetricThetaElement
import Definitions.hex_20.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LinearUniformisationTorsionMapIsLinear
import Definitions.hex_58.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenMulPullPowUnif
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairing
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsThetaOfField
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_15.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWFinal
import Definitions.hex_8c.hex_25.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_RepsXSt
import Definitions.hex_f3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymmetricThetaElementLevelFourSquareStatement
import Definitions.hex_68.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationBundleSymmetricPullbackOfUniformisatStatement
import Definitions.hex_fa.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetrySignsTwoTorsionRelationOfLbIsoStatement
import Definitions.hex_dc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiEqTauFromSignRelationFourTorsionStatement
import Definitions.hex_58.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiEqTauOfBundlePrimitiveForEndomorphism
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_65.hex_c8.Thm_GlobalTheory_UU_Eqv_pull_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_b2.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pull_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.PsiSign
open GlobalTheory.UT.SymFrame GlobalTheory.UT.PsiPull GlobalTheory.UT.CoefBasic

theorem GlobalTheory.PsiSign.pull_val : AllUF fun {R} _ _ {_} {D} {A} {G} _ _ U F _ _ => ∀ (E : EndU U.toUnifPre),
    Function.Injective E.h → ∀ ν : ℕ, 1 ≤ ν →
    (∃ β : LB.Gen (LB.LinComb U.LG.L (K := Fin 2) ![𝟙 _, E.aG.left] ![(ν : ℤ), -((1 : ℕ) : ℤ)]), β.IsGen) →
    ∀ κ : LB.Gen (kapLB D.toPre E.aB ν 1), Normd κ → ∀ w₀ : W0 U.toUnifPre, w₀.IsGen →
    ∃ α : LB.Gen (LB.LinComb A.L (K := Fin 2)
      ![(snd (TFK (R := R) F) A.A).left, (snd (TFK (R := R) F) A.A ≫ E.aA).left] ![(ν : ℤ), -((1 : ℕ) : ℤ)]), α.IsGen ∧
      ∀ (t : SecA A F 1) (t' : SecA A F ν) s s', U.ExpandsF F 1 w₀ t s → U.ExpandsF F ν w₀ t' s' →
      IsTwistPull A.A A.L (lift (fst _ _) (snd (TFK (R := R) F) A.A ≫ E.aA)) _ (lift_snd _ _) ν (1 : ℕ) α t t' →
      ∀ χ (b : TF (R := R) F ⟶ D.toPre.P.A) (z : (TF (R := R) F).left) J, Good D.toPre.P.L z J →
        sval (s'.s (E.h χ)) (lift (𝟙 (TF (R := R) F)) b).left z J * (rigV D.toPre (TF (R := R) F).hom z J).val =
          sval (s.s χ) (lift (𝟙 (TF (R := R) F)) (b ≫ E.aB)).left z J *
            (val (E.u χ) b.left z J * val κ b.left z J * rigV D.toPre (TF (R := R) F).hom z J ^ ν).val := by sorry
