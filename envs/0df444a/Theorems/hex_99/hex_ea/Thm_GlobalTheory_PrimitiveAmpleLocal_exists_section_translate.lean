-- Prove2me | Theorems.hex_99.hex_ea.Thm_GlobalTheory_PrimitiveAmpleLocal_exists_section_translate
-- name    : GlobalTheory.PrimitiveAmpleLocal.exists_section_translate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:50:32.16842+00:00
-- url     : https://prove2.me/theorems/99ead98b-6850-5459-b005-2f298a9f9629
-- title:
--   Primitive Ample Local: exists section translate
-- statement:
--   The Primitive Ample Local construction uses the exists section translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveBundleEqTranslateAmpleNoetherianLocal.lean#L97-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveBundleEqTranslateAmpleNoetherianLocal.lean#L97-L177

import Mathlib
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_92.hex_b7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelToroidalPolCharts_b3217ed998ffde8d
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecCmp
import Definitions.hex_63.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionPrimitiveBundleTranslateLocalRing
import Definitions.hex_e2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHoldStatement
import Definitions.hex_0e.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointTranslatePrimitiveOfAmpleKTrivialStatement
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_df.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveBundleEqTranslateAmpleNoetherianLocal
import Theorems.hex_e0.hex_46.Thm_GlobalTheory_PrimitiveOverLocalRing_exists_section_translate
import Theorems.hex_53.hex_76.Thm_GlobalTheory_PrimitiveOverValuationRing_exists_geometric_point
import Theorems.hex_c3.hex_0a.Thm_GlobalTheory_PrimitiveOverValuationRing_exists_section_translate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PrimitiveAmpleLocal
open GlobalTheory.CechPic GlobalTheory.StabFlat
open GlobalTheory.PrimitiveOverLocalRing hiding exists_section_translate
open GlobalTheory.PrimitiveOverValuationRing hiding exists_geometric_point exists_section_translate

theorem GlobalTheory.PrimitiveAmpleLocal.exists_section_translate : ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (B : Over (Sp A)) [GrpObj B] [IsCommMonObj B] (g : ℕ) (L O : LB B.left), IsAbelianScheme B → SmoothOfRelativeDimension g B.hom → L.IsLB → RelAmple B L → KTriv B L → (∃ t : LB.Gen (Theta B L), t.IsGen) → O.IsLB → (∃ u : LB.Gen (abelian₂ B O), u.IsGen) → ∃ x : 𝟙_ _ ⟶ B, LBIso O (LB.LinComb L (K := Fin 2) ![((toUnit B ≫ x) * 𝟙 B).left, 𝟙 B.left] ![1, -1]) := by sorry
