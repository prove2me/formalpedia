-- Prove2me | Theorems.hex_50.hex_4e.Thm_GlobalTheory_ZM_SFamModel_exists_pelRep_isPEL
-- name    : GlobalTheory.ZM.SFamModel.exists_pelRep_isPEL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:46:08.318433+00:00
-- url     : https://prove2.me/theorems/504e31f7-d4e8-5347-a4dc-5724d8681899
-- title:
--   SFam Model: exists pel Rep is PEL
-- statement:
--   The SFam Model construction uses the exists pel Rep is PEL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ModuliSpaces/ExistsPelRepIsPEL.lean#L273-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ModuliSpaces/ExistsPelRepIsPEL.lean#L273-L280

import Mathlib
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_NotPelRepOfTwoPoints
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MulLeftCompOfPullbackPointEquivMul
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_20.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsCyclotomicBaseRingInvertingPrime
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsIsE8IsSharpBasis
import Definitions.hex_3d.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsPelRepIsPEL
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.SFamModel
open Out.Inh GlobalTheory.ZM.Model GlobalTheory.ZM.DimZero
variable {o : Type} [CommRing o] {S S' : Scheme.{0}} {k : ℕ}

theorem GlobalTheory.ZM.SFamModel.exists_pelRep_isPEL {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) {J : Type} (a : J → 𝓞 E)
    (ρ : ℂ) (hk : k ≠ 0) : ∃ (t : TObj 0 k J (baseC k hk) (𝟙 (Sp ℂ))) (τ : SAB H (Sp ℂ)) (lev : _),
      PELRep (Test.zeroDatum H) a (zeroBas H) ρ t ∧ IsPEL (Test.zeroDatum H) a (zeroBas H) ρ t τ ∧
        LevUnder (Test.zeroDatum H) a (zeroBas H) t τ lev := by sorry
