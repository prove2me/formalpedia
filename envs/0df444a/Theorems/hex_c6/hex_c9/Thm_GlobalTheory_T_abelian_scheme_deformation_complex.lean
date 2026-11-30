-- Prove2me | Theorems.hex_c6.hex_c9.Thm_GlobalTheory_T_abelian_scheme_deformation_complex
-- name    : GlobalTheory.T.abelian_scheme_deformation_complex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:16:00.565143+00:00
-- url     : https://prove2.me/theorems/c6c9920d-5804-5447-a605-c87d8cc7a290
-- title:
--   T: abelian scheme deformation complex
-- statement:
--   The T construction uses the abelian scheme deformation complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeDeformationComplexStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeDeformationComplexStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ee.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDeformationComplex
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_39.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDeformationComplexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.abelian_scheme_deformation_complex : ∀ (A₀ : Over (Sp ℂ)) [GrpObj A₀] (g : ℕ), IsAbelianScheme A₀ → SmoothOfRelativeDimension g A₀.hom → ∀ (D : Type) [CommRing D] [Algebra ℂ D] (π : D →+* ℂ), (∀ a : ℂ, π (algebraMap ℂ D a) = a) → ∃ (A' : Over (Sp D)) (_ : GrpObj A') (q : A'.left ⟶ A₀.left) (i : A₀.left ⟶ A'.left), IsAbelianScheme A' ∧ SmoothOfRelativeDimension g A'.hom ∧ IsGrpPullback A' A₀ (spMap (algebraMap ℂ D)) q ∧ IsGrpPullback A₀ A' (spMap π) i ∧ i ≫ q = 𝟙 _ := by sorry
