-- Prove2me | Theorems.hex_4e.hex_7b.Thm_GlobalTheory_ConstTheta_torsion_const
-- name    : GlobalTheory.ConstTheta.torsion_const
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:09:39.878335+00:00
-- url     : https://prove2.me/theorems/4e7bfffa-eb79-495b-9633-3433c0a22137
-- title:
--   Const Theta: torsion const
-- statement:
--   The Const Theta construction uses the torsion const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ThetaLevelAbelianSchemeConstOverDualNumbers.lean#L96-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ThetaLevelAbelianSchemeConstOverDualNumbers.lean#L96-L124

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_0a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SubsingletonSpDualNumber
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_11.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FormallyUnramifiedMulInvertibleInteger
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenInfOfIsSeparated
import Definitions.hex_88.hex_11.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfSmallExtension
import Definitions.hex_c5.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelAbelianSchemeConstOverDualNumbers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.ConstTheta
open GlobalTheory.CechPic
variable {K : Type} [Field K]
variable {A : Over (Sp (DualNumber K))} {A₀ : Over (Sp K)} [GrpObj A] [GrpObj A₀] {io : A₀.left ⟶ A.left}
  {ψ : A.left ⟶ A₀.left}

theorem GlobalTheory.ConstTheta.torsion_const [IsCommMonObj A₀]
    (hψ : IsGrpPullback A A₀ (spMap (algebraMap K (DualNumber K))) ψ) (e : io ≫ ψ = 𝟙 _) {n : ℕ}
    (hn : IsUnit (n : Γ(Sp K, ⊤))) (y : Out.baseOver _ ⟶ A) (y₀ : Out.baseOver _ ⟶ A₀) (hy : y ^ n = 1)
    (hy₀ : y₀ ^ n = 1) (h : y₀.left ≫ io = spMap (TrivSqZeroExt.fstHom K K K).toRingHom ≫ y.left) :
    y.left ≫ ψ = spMap (algebraMap K (DualNumber K)) ≫ y₀.left := by sorry
