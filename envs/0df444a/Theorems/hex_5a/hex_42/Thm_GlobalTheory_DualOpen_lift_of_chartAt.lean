-- Prove2me | Theorems.hex_5a.hex_42.Thm_GlobalTheory_DualOpen_lift_of_chartAt
-- name    : GlobalTheory.DualOpen.lift_of_chartAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:36:58.888518+00:00
-- url     : https://prove2.me/theorems/5a420720-030d-53f8-9e6f-810b62a1f57b
-- title:
--   Dual Open: lift of chart At
-- statement:
--   The Dual Open construction uses the lift of chart At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsIsoSpMapDnFst.lean#L85-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsIsoSpMapDnFst.lean#L85-L97

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsIsoSpMapDnFst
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualOpen
variable {S : Scheme.{0}}
variable (A : Over S) [GrpObj A] {U : Over S} (M : LB (A ⊗ U).left)
variable {A M}
omit [GrpObj A]

theorem GlobalTheory.DualOpen.lift_of_chartAt {C C' : Type} [CommRing C] [IsLocalRing C] [CommRing C'] [Nontrivial C'] (s : Sp C ⟶ S)
    (φ : C →+* C') (hφ : Function.Surjective φ) (N : LB (A ⊗ Over.mk s).left) (h : ChartAt A M N)
    (u₀ : Over.mk (spMap φ ≫ s) ⟶ U) (h₀ : Same A N M (ptMap s φ) u₀) :
    ∃ u : Over.mk s ⟶ U, Same A N M (𝟙 _) u := by sorry
