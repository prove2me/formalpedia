-- Prove2me | Theorems.hex_7b.hex_c2.Thm_GlobalTheory_PowUnif_exists_frame
-- name    : GlobalTheory.PowUnif.exists_frame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T18:53:34.006383+00:00
-- url     : https://prove2.me/theorems/7bc21643-7df7-435a-b484-a77ff55e264d
-- title:
--   Pow Unif: exists frame
-- statement:
--   The Pow Unif construction uses the exists frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsHolomorphicUniformisationPowerThetaKeyDatu.lean#L146-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsHolomorphicUniformisationPowerThetaKeyDatu.lean#L146-L203

import Mathlib
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_7c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_HolFamilyOfIsPullback
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_d1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicUniformisationPowerThetaKeyDatu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PowUnif

theorem GlobalTheory.PowUnif.exists_frame {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y : Scheme.{0}} {c : E → (Sp ℂ ⟶ Y)}
    (hc : IsHolFamily c) {L : LB X} (hL : L.IsLB) {L' : LB Y} (hL' : L'.IsLB) {K : Type} [Fintype K]
    (φ : K → (Y ⟶ X)) (w : LB.Iso L' (LB.LinComb L φ (fun _ => 1))) (hw : w.IsGen) (fr : K → L.ι → E → ℂ)
    (hhol : ∀ k i, DifferentiableOn ℂ (fr k i) {z | ⊤ ≤ (c z ≫ φ k) ⁻¹ᵁ L.U i})
    (hne : ∀ k i z, ⊤ ≤ (c z ≫ φ k) ⁻¹ᵁ L.U i → fr k i z ≠ 0)
    (hco : ∀ k i i' z, ⊤ ≤ (c z ≫ φ k) ⁻¹ᵁ (L.U i ⊓ L.U i') →
      fr k i z = valAt' (c z ≫ φ k) (L.U i ⊓ L.U i') (L.g i i').val * fr k i' z) :
    ∃ fr' : L'.ι → E → ℂ, (∀ b, DifferentiableOn ℂ (fr' b) {z | ⊤ ≤ c z ⁻¹ᵁ L'.U b}) ∧
      (∀ b z, ⊤ ≤ c z ⁻¹ᵁ L'.U b → fr' b z ≠ 0) ∧
      (∀ b b' z, ⊤ ≤ c z ⁻¹ᵁ (L'.U b ⊓ L'.U b') →
        fr' b z = valAt' (c z) (L'.U b ⊓ L'.U b') (L'.g b b').val * fr' b' z) ∧
      ∀ jj b z, ⊤ ≤ c z ⁻¹ᵁ LB.wchart L φ jj → ⊤ ≤ c z ⁻¹ᵁ L'.U b →
        ∏ k, fr k (jj k) z = valAt' (c z) (LB.wchart L φ jj ⊓ L'.U b) (w.s (jj, b)).val * fr' b z := by sorry
