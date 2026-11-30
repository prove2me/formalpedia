-- Prove2me | Theorems.hex_d9.hex_02.Thm_GlobalTheory_Points_PtsOver_map_map
-- name    : GlobalTheory.Points.PtsOver.map_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:43:52.827546+00:00
-- url     : https://prove2.me/theorems/d902e527-e362-4196-bb3c-1733f0c9c103
-- title:
--   Pts Over: map map
-- statement:
--   The Pts Over construction uses the map map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemRangeCompIffOfIsClosedImmersion.lean#L198-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemRangeCompIffOfIsClosedImmersion.lean#L198-L201

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {C : Type} [CommRing C] {X Y Z : Scheme.{0}}

theorem GlobalTheory.Points.PtsOver.map_map {S : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S} (g : X ⟶ Y) (hg : g ≫ q = p)
    (k : Y ⟶ Z) (hk : k ≫ r = q) (s : Sp C ⟶ S) (x : PtsOver p s) :
    PtsOver.map k hk s (PtsOver.map g hg s x) =
      PtsOver.map (g ≫ k) (by rw [Category.assoc, hk, hg]) s x := by sorry
