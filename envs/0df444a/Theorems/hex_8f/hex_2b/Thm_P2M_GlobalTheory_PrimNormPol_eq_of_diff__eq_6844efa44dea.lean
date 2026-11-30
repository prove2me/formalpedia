-- Prove2me | Theorems.hex_8f.hex_2b.Thm_P2M_GlobalTheory_PrimNormPol_eq_of_diff__eq_6844efa44dea
-- name    : P2M_GlobalTheory_PrimNormPol_eq_of_diff__eq_6844efa44dea
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:14:03.243292+00:00
-- url     : https://prove2.me/theorems/8f2b3b55-9850-5b6c-92da-bd425d142935
-- title:
--   P2 M Global Theory Prim Norm Pol eq of diff  eq 6844efa44dea: P2 M Global Theory Prim Norm Pol eq of diff  eq 6844efa44dea
-- statement:
--   The P2 M Global Theory Prim Norm Pol eq of diff  eq 6844efa44dea construction uses the P2 M Global Theory Prim Norm Pol eq of diff  eq 6844efa44dea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/NormalisedPolarisation.lean#L66-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/NormalisedPolarisation.lean#L66-L74

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_ee.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NormalisedPolarisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PrimNormPol
open GlobalTheory.MulPull GlobalTheory.PrimNorm
variable {A U : Type} [CommGroup A] [CommGroup U] {m : A → U}

theorem P2M_GlobalTheory_PrimNormPol_eq_of_diff__eq_6844efa44dea {n : A → U} {x y : A} (h : diff₂ n x y = diff₂ m x y) (h₁ : n (x * y) = n y)
    (h₂ : n (x * 1) = n 1) (h₃ : m x = 1) (h₄ : m 1 = 1) : m (x * y) ^ (1 : ℤ) * m y ^ (-1 : ℤ) = 1 := by sorry

alias «GlobalTheory».«PrimNormPol».«eq_of_diff₂_eq» := P2M_GlobalTheory_PrimNormPol_eq_of_diff__eq_6844efa44dea
