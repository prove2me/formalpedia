-- Prove2me | Theorems.hex_9e.hex_71.Thm_GlobalTheory_IntegralTorsionImage_secLin_translate
-- name    : GlobalTheory.IntegralTorsionImage.secLin_translate
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:45:48.62501+00:00
-- url     : https://prove2.me/theorems/9e714ad4-0164-5a40-8ff5-1513483922be
-- title:
--   Integral Torsion Image: sec Lin translate
-- statement:
--   The Integral Torsion Image construction uses the sec Lin translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/QkToAkUOfIntegralTorsionPoint.lean#L145-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/QkToAkUOfIntegralTorsionPoint.lean#L145-L157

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
variable {F : Type} [CommRing F] {X Y Y' : Scheme.{0}} {L : LB X} {K K₃ : Type} [Fintype K] [Fintype K₃]

theorem GlobalTheory.IntegralTorsionImage.secLin_translate (hL : L.IsLB) {φ : K → (Y ⟶ X)} {φ₁ : K → (Y' ⟶ X)} {ε : K → ℤ} {φ₃ : K₃ → (Y ⟶ X)}
    {ε₃ : K₃ → ℤ} {u : LB.Gen (LB.LinComb L φ₃ ε₃)} {p : Y' ⟶ Y} {τ : Y ⟶ Y} {τ' : Y' ⟶ Y'} (hτ : τ' ≫ p = p ≫ τ)
    {π : Y' ⟶ Spec (CommRingCat.of F)} (hπ : τ' ≫ π = π) {n : ℕ} {c : Fin n → F} (a : F)
    {σ σ' : Fin n → LB.Sec (LB.LinComb L φ ε)} (hσ : ∀ i, GeneratorPullback.SecRel L φ ε (σ' i) φ ε (σ i) τ φ₃ ε₃ u)
    {s s' : LB.Sec (LB.LinComb L φ₁ ε)} (hs : GeneratorPullback.SecLin L φ₁ ε s φ ε σ p (fun i => scal π (c i)))
    (hs' : ∀ y J, Good L y J → sval s' (𝟙 Y') y J = sval s τ' y J * (constHomVal π y a * (val u p y J).val)) :
    GeneratorPullback.SecLin L φ₁ ε s' φ ε σ' p (fun i => scal π (a * c i)) := by sorry
