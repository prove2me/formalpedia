-- Prove2me | Theorems.hex_99.hex_f7.Thm_GlobalTheory_GeomPointSections_exists_pullRel_up
-- name    : GlobalTheory.GeomPointSections.exists_pullRel_up
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:08:55.389669+00:00
-- url     : https://prove2.me/theorems/99f7b736-850b-466b-adc0-6f63bbe74728
-- title:
--   Geom Point Sections: exists pull Rel up
-- statement:
--   The Geom Point Sections construction uses the exists pull Rel up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/SecMInvariantEqBotOrUnivAtGeometricPoint.lean#L172-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/SecMInvariantEqBotOrUnivAtGeometricPoint.lean#L172-L180

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.GeomPointSections
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {K : Type} [Fintype K]
variable {w : LB.Iso L' (L.pull F)} {φ' : K → (Y' ⟶ X')} {φ : K → (Y ⟶ X)} {ε : K → ℤ} {h : Y' ⟶ Y}

theorem GlobalTheory.GeomPointSections.exists_pullRel_up (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB) {k : Y ⟶ Y'} (hk : k ≫ h = 𝟙 Y)
    (hk' : h ≫ k = 𝟙 Y') (hh : ∀ i, φ' i ≫ F = h ≫ φ i) (s' : LB.Sec (LB.LinComb L' φ' ε)) :
    ∃ s : LB.Sec (LB.LinComb L φ ε), PullRel w φ' φ ε h s.f s'.f := by sorry
