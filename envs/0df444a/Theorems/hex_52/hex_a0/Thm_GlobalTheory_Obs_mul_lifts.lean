-- Prove2me | Theorems.hex_52.hex_a0.Thm_GlobalTheory_Obs_mul_lifts
-- name    : GlobalTheory.Obs.mul_lifts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:29:11.866058+00:00
-- url     : https://prove2.me/theorems/52a02d42-0de9-5f4d-a9af-53efa08ac930
-- title:
--   Obs: mul lifts
-- statement:
--   The Obs construction uses the mul lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicationLiftsSquareZeroSmoothLift.lean#L77-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicationLiftsSquareZeroSmoothLift.lean#L77-L129

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_79.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareZeroSmoothLiftSystemPresentsStatement
import Definitions.hex_17.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareZeroAugmentedAlgebraStatement
import Definitions.hex_26.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RetractionLiftObstructionZeroOfLiftedSectionStatement
import Definitions.hex_01.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffinePairLiftsGlueToMorphismOfLiftsStatement
import Definitions.hex_78.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftHomOfReductionSquareZeroSmoothStatement
import Definitions.hex_33.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsNaturalOfObstructionOneZeroStatement
import Definitions.hex_9e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegreeOneObstructionClassStatement
import Definitions.hex_5e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPairRestrictBaseChangeBijectiveStatement
import Definitions.hex_1d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicationLiftsSquareZeroSmoothLift
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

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
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Obs
open MulLift

theorem GlobalTheory.Obs.mul_lifts : FormSt → AxesVanishingExtendedDegOne → ∀ (R R₀ : Type) [CommRing R] [CommRing R₀] (I : Ideal R) (hI : I ^ 2 = 0)
    (π : R →+* R₀) (hπ : Function.Surjective π) (hk : RingHom.ker π = I) (A₀ : Over (Sp R₀)) [GrpObj A₀] (g : ℕ),
    IsAbelianScheme A₀ → SmoothOfRelativeDimension g A₀.hom → ∀ (X : Over (Sp R)) (i : A₀.left ⟶ X.left),
    IsPullback i A₀.hom X.hom (spMap π) → Smooth X.hom → ∀ (e : Sp R ⟶ X.left), e ≫ X.hom = 𝟙 _ →
    (1 : Over.mk (𝟙 (Sp R₀)) ⟶ A₀).left ≫ i = spMap π ≫ e → ∀ (l : (A₀ ⊗ A₀).left ⟶ (X ⊗ X).left),
    l ≫ (fst X X).left = (fst A₀ A₀).left ≫ i → l ≫ (snd X X).left = (snd A₀ A₀).left ≫ i →
    ∃ m : X ⊗ X ⟶ X, l ≫ m.left = (μ[A₀]).left ≫ i := by sorry
