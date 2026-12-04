-- Prove2me | Theorems.hex_7e.hex_73.Thm_GlobalTheory_T_res0_bijective_of_affine_intersections_of_iSup_eq_top
-- name    : GlobalTheory.T.res0_bijective_of_affine_intersections_of_iSup_eq_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:47:12.592753+00:00
-- url     : https://prove2.me/theorems/7e73014e-8c4e-595f-a675-88ac16a380c1
-- title:
--   T: res0 bijective of affine intersections of i Sup eq top
-- statement:
--   The T construction uses the res0 bijective of affine intersections of i Sup eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictCompatibleFamilyToIntersectionsBijectiveStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictCompatibleFamilyToIntersectionsBijectiveStatement.lean#L14-L15

import Mathlib
import Definitions.hex_07.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictCompatibleFamilyToIntersectionsBijective
import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_a6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardNonempty
import Definitions.hex_10.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictCompatibleFamilyToIntersectionsBijectiveStatement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CechPoset
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.res0_bijective_of_affine_intersections_of_iSup_eq_top : ∀ {R : Type} [CommRing R] {X : Scheme.{0}} (s : X ⟶ Sp R) {κ : Type} [LinearOrder κ] [Fintype κ] (D : κ → X.Opens) (hD : ∀ I : Finset κ, I.Nonempty → IsAffineOpen (⨅ i ∈ I, D i)), ⨆ i, D i = ⊤ → Function.Bijective (res0 s D hD) := by sorry
