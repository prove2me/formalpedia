-- Prove2me | Theorems.hex_55.hex_95.Thm_GlobalTheory_LBGlue_isLB_glue
-- name    : GlobalTheory.LBGlue.isLB_glue
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:09:45.658642+00:00
-- url     : https://prove2.me/theorems/5595f46c-5522-57c9-91d0-58b85fdaec7a
-- title:
--   LBGlue: is LB glue
-- statement:
--   The LBGlue construction uses the is LB glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleLiftOfStrictCocycle.lean#L73-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleLiftOfStrictCocycle.lean#L73-L92

import Definitions.hex_47.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThickId
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_d8.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleLiftOfStrictCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Obs GlobalTheory.LBLift
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LBGlue
variable {R : Type} [CommRing R] {X X₀ : Scheme.{0}} {s : X ⟶ Sp R} {i : X₀ ⟶ X} {L : LB X₀}
variable (u : C1 (smallG i L ⋙ OAff s)) (hu : ∀ t t' a, IsUnit (u t t' a))
variable {u hu}
variable (u hu)
variable {u hu}

theorem GlobalTheory.LBGlue.isLB_glue (hm : mdef _ u = 0) (hB : IsBasis (smallG i L)) : (glueLB u hu hm hB).IsLB := by sorry
