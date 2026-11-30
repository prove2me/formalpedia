-- Prove2me | Theorems.hex_81.hex_58.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_of_res_eq__bdb6499f34ce
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_of_res_eq__bdb6499f34ce
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:51:27.173797+00:00
-- url     : https://prove2.me/theorems/8158b700-80ec-5009-a87e-bb5fc3a676cb
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Geo Tor gm of res eq  bdb6499f34ce: P2 M Reciprocity Theory Chart Restriction G Geo Tor gm of res eq  bdb6499f34ce
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Geo Tor gm of res eq  bdb6499f34ce construction uses the P2 M Reciprocity Theory Chart Restriction G Geo Tor gm of res eq  bdb6499f34ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ToStkAInjective.lean#L194-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ToStkAInjective.lean#L194-L199

import Definitions.hex_0f.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsIsoPairOfEq
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
variable {X X' Y Y' Y'' : Scheme.{0}}

theorem P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_of_res_eq__bdb6499f34ce {V U₁ U₂ U₃ U₄ : Y.Opens} {h₁ : V ≤ U₁} {h₂ : V ≤ U₂} {h₃ : V ≤ U₃}
    {h₄ : V ≤ U₄} {a : Γ(Y, U₁)ˣ} {b : Γ(Y, U₂)ˣ} {c : Γ(Y, U₃)ˣ} {d : Γ(Y, U₄)ˣ}
    (H : res h₁ a * res h₂ b = res h₃ c * res h₄ d) {Z : Scheme.{0}} (f : Z ⟶ Y) {y : Z} (hy : f y ∈ V) :
    gm f y U₁ a * gm f y U₂ b = gm f y U₃ c * gm f y U₄ d := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«Geo».«Tor».«gm_of_res_eq'» := P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_of_res_eq__bdb6499f34ce
