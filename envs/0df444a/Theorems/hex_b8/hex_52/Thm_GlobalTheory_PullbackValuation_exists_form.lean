-- Prove2me | Theorems.hex_b8.hex_52.Thm_GlobalTheory_PullbackValuation_exists_form
-- name    : GlobalTheory.PullbackValuation.exists_form
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T07:47:13.997269+00:00
-- url     : https://prove2.me/theorems/b852194b-dc27-5084-b2d8-62700366df47
-- title:
--   Pullback Valuation: exists form
-- statement:
--   The Pullback Valuation construction uses the exists form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsIntegralBasis.lean#L29-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsIntegralBasis.lean#L29-L81

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_9e.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullbackValuationInvarianceOf
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfEq
import Definitions.hex_61.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralBasis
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PullbackValuation
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation

theorem GlobalTheory.PullbackValuation.exists_form {V F : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field F] [Algebra V F]
    {ϖ : V} (hϖ : Irreducible ϖ) (v : AddValuation F (WithTop ℚ))
    (hinj : Function.Injective (algebraMap V F)) (h0 : ∀ t, 0 ≤ v (algebraMap V F t)) (h1 : 0 < v (algebraMap V F ϖ))
    {n : ℕ} (b : Fin n → F) (hb : ∀ i, 0 ≤ v (b i)) (i₀ : Fin n) (hi₀ : b i₀ = 1) :
    ∃ l : Submodule.span V (Set.range b) →ₗ[V] V, IsUnit (l ⟨b i₀, Submodule.subset_span ⟨i₀, rfl⟩⟩) ∧
      ∀ x : Submodule.span V (Set.range b), 0 < v x.1 → ϖ ∣ l x := by sorry
