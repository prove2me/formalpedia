-- Prove2me | Theorems.hex_98.hex_15.Thm_P2M_GlobalTheory_CechHOneInj_min__pair_59f6f6398066
-- name    : P2M_GlobalTheory_CechHOneInj_min__pair_59f6f6398066
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:00:50.338041+00:00
-- url     : https://prove2.me/theorems/9815c47e-ae47-5f45-aa4f-373ac185cc25
-- title:
--   P2 M Global Theory Cech HOne Inj min  pair 59f6f6398066: P2 M Global Theory Cech HOne Inj min  pair 59f6f6398066
-- statement:
--   The P2 M Global Theory Cech HOne Inj min  pair 59f6f6398066 construction uses the P2 M Global Theory Cech HOne Inj min  pair 59f6f6398066 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCechPrimitiveOfImageCoboundary.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCechPrimitiveOfImageCoboundary.lean#L31-L33

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_a6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardNonempty
import Definitions.hex_2f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechPrimitiveOfImageCoboundary
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CechPoset
open GlobalTheory GlobalTheory.CechHOneInj
variable {κ : Type} [LinearOrder κ] {R : Type} [CommRing R] (F : (NE κ)ᵒᵖ ⥤ CommAlgCat.{0} R)

theorem P2M_GlobalTheory_CechHOneInj_min__pair_59f6f6398066 {i j : κ} (h : i < j) : ({i, j} : Finset κ).min' (Finset.insert_nonempty _ _) = i := by sorry

alias «GlobalTheory».«CechHOneInj».«min'_pair» := P2M_GlobalTheory_CechHOneInj_min__pair_59f6f6398066
