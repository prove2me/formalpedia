-- Prove2me | Theorems.hex_a0.hex_19.Thm_GlobalTheory_IntegralTorsionImage_exists_unit_ratio
-- name    : GlobalTheory.IntegralTorsionImage.exists_unit_ratio
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:13:26.913158+00:00
-- url     : https://prove2.me/theorems/a0193dfc-12aa-54c6-8863-569ed71a88f2
-- title:
--   Integral Torsion Image: exists unit ratio
-- statement:
--   The Integral Torsion Image construction uses the exists unit ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/QkToAkUOfIntegralTorsionPoint.lean#L62-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/QkToAkUOfIntegralTorsionPoint.lean#L62-L107

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_0c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIndepCoords
import Definitions.hex_3e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointQkStatement
import Definitions.hex_e4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTranslateTorsionStatement
import Definitions.hex_a3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUOfIntegralTorsionPoint
import Theorems.hex_9f.hex_68.Thm_GlobalTheory_BoxExpansion_pw_trans
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ef.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pw_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.IntegralTorsionImage
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding pw pw_trans
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FieldBaseChange GlobalTheory.BoxExpansion
variable {X X₁ X₂ Y Y' : Scheme.{0}} {K K' K₃ : Type} [Fintype K] [Fintype K'] [Fintype K₃]

theorem GlobalTheory.IntegralTorsionImage.exists_unit_ratio {L₁ : LB X₁} {L₂ : LB X₂} (hL₁ : L₁.IsLB) (hL₂ : L₂.IsLB) {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    {w : LB.Iso (L₁.pull f₁) (L₂.pull f₂)} (hw : w.IsGen) (ψ : K → (Y' ⟶ Y)) {ε : K → ℤ}
    {φ₁ : K → (Y' ⟶ X₁)} {φ₂ : K → (Y' ⟶ X₂)} (h₁ : ∀ k, φ₁ k = ψ k ≫ f₁) (h₂ : ∀ k, φ₂ k = ψ k ≫ f₂)
    {t₁ : LB.Gen (LB.LinComb L₁ φ₁ ε)} {t₂ : LB.Gen (LB.LinComb L₂ φ₂ ε)} (ht₁ : t₁.IsGen) (ht₂ : t₂.IsGen) :
    ∃ u : Γ(Y', ⊤)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) (J₁ J₂), Good L₁ z J₁ → Good L₂ z J₂ →
      (∏ k, pw w (r ≫ ψ k) z (J₁ ((r ≫ ψ k) ≫ f₁)) (J₂ ((r ≫ ψ k) ≫ f₂)) ^ ε k) * val t₁ r z J₁ =
        gm r z ⊤ u * val t₂ r z J₂ := by sorry
