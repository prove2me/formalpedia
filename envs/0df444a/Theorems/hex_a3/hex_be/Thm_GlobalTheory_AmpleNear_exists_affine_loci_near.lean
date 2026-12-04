-- Prove2me | Theorems.hex_a3.hex_be.Thm_GlobalTheory_AmpleNear_exists_affine_loci_near
-- name    : GlobalTheory.AmpleNear.exists_affine_loci_near
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:11:34.591315+00:00
-- url     : https://prove2.me/theorems/a3bec583-e577-5ed6-9b8d-a44b185fa58b
-- title:
--   Ample Near: exists affine loci near
-- statement:
--   The Ample Near construction uses the exists affine loci near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/RelAmpleNearFibreFlatProjective.lean#L261-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/RelAmpleNearFibreFlatProjective.lean#L261-L302

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_9a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FirstCohomologyVanishesOfIsoOfIsGen
import Definitions.hex_6c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SerreVanishingH1Twist
import Definitions.hex_de.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSectionLiftFibreNoFirstCohomologyStatement
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionPull
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfIsProjBy
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfVeryAmpleBy
import Definitions.hex_1f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPw
import Definitions.hex_32.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPwOfAffineLoci
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_db.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RelAmpleNearFibreFlatProjective
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw TopologicalSpace
open GlobalTheory GlobalTheory.AmpleNear
variable {Y Y₀ : Scheme.{0}} {R K : Type} [CommRing R] [Field K]

theorem GlobalTheory.AmpleNear.exists_affine_loci_near (f : Y ⟶ Spec (CommRingCat.of R)) [IsProper f] (H : LB Y)
    (hH : H.IsLB) {n : ℕ} (s : Fin (n + 1) → LB.Sec H) (g : R →+* K) (π : Y₀ ⟶ Y)
    (f₀ : Y₀ ⟶ Spec (CommRingCat.of K)) (h : IsPullback π f₀ f (Spec.map (CommRingCat.ofHom g)))
    (hs : ⨆ i, π ⁻¹ᵁ nonzeroLocus (s i) = ⊤) (hs' : ∀ i, IsAffineOpen (π ⁻¹ᵁ nonzeroLocus (s i))) :
    ∃ r : R, g r ≠ 0 ∧ ∀ (Y' : Scheme.{0}) (π' : Y' ⟶ Y) f', IsPullback π' f' f
      (Scheme.Opens.ι (X := Spec (CommRingCat.of R)) (PrimeSpectrum.basicOpen r)) →
      ⨆ i, π' ⁻¹ᵁ nonzeroLocus (s i) = ⊤ ∧ ∀ i, IsAffineOpen (π' ⁻¹ᵁ nonzeroLocus (s i)) := by sorry
