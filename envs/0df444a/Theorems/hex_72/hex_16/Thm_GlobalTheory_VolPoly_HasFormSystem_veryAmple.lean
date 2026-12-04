-- Prove2me | Theorems.hex_72.hex_16.Thm_GlobalTheory_VolPoly_HasFormSystem_veryAmple
-- name    : GlobalTheory.VolPoly.HasFormSystem.veryAmple
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:42:58.39127+00:00
-- url     : https://prove2.me/theorems/721653a9-e728-5635-bd6d-af8b2ba6235c
-- title:
--   Has Form System: very Ample
-- statement:
--   The Has Form System construction uses the very Ample property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsHomogeneousVolumeVeryAmpleProducts.lean#L354-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsHomogeneousVolumeVeryAmpleProducts.lean#L354-L362

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_57.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsMultigradedHilbertPoly
import Definitions.hex_9a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomogeneousFormEqHighPowerSection
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphism
import Definitions.hex_ce.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolarizedAbelianAmpleExistsPositiveVolume
import Definitions.hex_cb.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHomogeneousVolumeVeryAmpleProducts
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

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
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.VolPoly
open GlobalTheory.AbLaw GlobalTheory.AbLaw.Segre ReciprocityTheory.ChartRestriction.G.Out
variable {K : Type} [Field K] {X : Scheme.{0}}
variable {J : Type} {U : J → X.Opens}
variable {r : ℕ} {σ : Type} (G : Fin r → ∀ i j, Γ(X, U i ⊓ U j)ˣ)
variable {G}

theorem GlobalTheory.VolPoly.HasFormSystem.veryAmple {p : X ⟶ Sp K} {w : σ → Fin r → ℕ}
    {v : σ → ∀ j, Γ(X, U j)} {g : ∀ i j, Γ(X, U i ⊓ U j)ˣ} {n : Fin r → ℕ}
    (h : HasFormSystem p w v g n) : ∃ (m : ℕ) (t : Fin (m + 1) → LB.Sec ⟨J, U, g⟩), VeryAmpleBy p _ t ∧
      ∀ a, ∃ F : MvPolynomial σ K, F.IsWeightedHomogeneous w n ∧
        (t a).f = MvPolynomial.eval₂Hom (cstPi p U) v F := by sorry
