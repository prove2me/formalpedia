-- Prove2me | Theorems.hex_7f.hex_39.Thm_GlobalTheory_TwistSplit_exists_units
-- name    : GlobalTheory.TwistSplit.exists_units
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:15:41.722162+00:00
-- url     : https://prove2.me/theorems/7f39caa0-2906-5f37-baca-c8be71591aaf
-- title:
--   Twist Split: exists units
-- statement:
--   The Twist Split construction uses the exists units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FinrankSectionsPullbackMulByNTwists.lean#L219-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FinrankSectionsPullbackMulByNTwists.lean#L219-L253

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphism
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_9f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyEquivPiOfWeights
import Definitions.hex_1a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenTranslEqPairing
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_d7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinrankSectionsPullbackMulByNTwists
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
open GlobalTheory GlobalTheory.TwistSplit
open GlobalTheory.MulSplit GlobalTheory.SecDim
variable {K : Type} [Field K] {Y : Scheme.{0}} {M N : LB Y} {q : Y ⟶ Y} {G : Type} {τ : G → (Y ⟶ Y)}

theorem GlobalTheory.TwistSplit.exists_units {X : Scheme.{0}} {L : LB X} (hL : L.IsLB) {I : Type} [Fintype I] (φ : I → (Y ⟶ X)) (ε : I → ℤ)
    (hτq : ∀ g, τ g ≫ q = q) (w : (LB.LinComb L (fun k => q ≫ φ k) ε).Gen) (hw : w.IsGen)
    (c : G → ∀ y : Y, Y.presheaf.stalk y)
    (hc : ∀ g (y : Y) J, Good L y J → (val w (τ g) y J).val = c g y * (val w (𝟙 Y) y J).val) :
    ∃ u : ∀ l, Γ(Y, q ⁻¹ᵁ (LB.LinComb L φ ε).U l)ˣ,
      (∀ (y : Y) l l', q y ∈ (LB.LinComb L φ ε).U l → q y ∈ (LB.LinComb L φ ε).U l' →
        gm (𝟙 Y) y (q ⁻¹ᵁ (LB.LinComb L φ ε).U l) (u l) =
          gm (𝟙 Y ≫ q) y ((LB.LinComb L φ ε).U l ⊓ (LB.LinComb L φ ε).U l') ((LB.LinComb L φ ε).g l l') *
            gm (𝟙 Y) y (q ⁻¹ᵁ (LB.LinComb L φ ε).U l') (u l')) ∧
      ∀ g (y : Y) l, q y ∈ (LB.LinComb L φ ε).U l →
        (gm (𝟙 Y ≫ τ g) y (q ⁻¹ᵁ (LB.LinComb L φ ε).U l) (u l)).val =
          c g y * (gm (𝟙 Y) y (q ⁻¹ᵁ (LB.LinComb L φ ε).U l) (u l)).val := by sorry
