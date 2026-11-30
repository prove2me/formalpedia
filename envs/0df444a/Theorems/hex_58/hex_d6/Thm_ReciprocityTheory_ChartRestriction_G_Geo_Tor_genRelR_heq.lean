-- Prove2me | Theorems.hex_58.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genRelR_heq
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.genRelR_heq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:59:50.610235+00:00
-- url     : https://prove2.me/theorems/58d64ab7-2de2-5126-9e19-c0e6f77d2e3d
-- title:
--   Tor: gen Rel R heq
-- statement:
--   The Tor construction uses the gen Rel R heq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ToStkAInjective.lean#L208-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ToStkAInjective.lean#L208-L214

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

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.genRelR_heq {A : Type} [CommRing A] {B B₀ : Scheme.{0}} {M : LB B} {M₀ : LB B₀} {φ φ' : B ⟶ B₀} (h : φ = φ')
    {w : LB.Iso M (M₀.pull φ)} {w' : LB.Iso M (M₀.pull φ')} (hw : HEq w w') {K : Type} [Fintype K]
    {pt : K → (Sp A ⟶ B)} {pt₀ : K → (Sp A ⟶ B₀)} {ε : K → ℤ} (t : LB.Gen (LB.LinComb M pt ε))
    (t₀ : LB.Gen (LB.LinComb M₀ pt₀ ε)) : GenRelR w t t₀ ↔ GenRelR w' t t₀ := by sorry
