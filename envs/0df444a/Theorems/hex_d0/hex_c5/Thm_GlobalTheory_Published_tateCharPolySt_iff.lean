-- Prove2me | Theorems.hex_d0.hex_c5.Thm_GlobalTheory_Published_tateCharPolySt_iff
-- name    : GlobalTheory.Published.tateCharPolySt_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:53:02.272999+00:00
-- url     : https://prove2.me/theorems/d0c535f9-8e35-516d-a980-5afff890e420
-- title:
--   Published: tate Char Poly St iff
-- statement:
--   The Published construction uses the tate Char Poly St iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/RosatiTraces/TateCharPolyStIffIsCharPoly.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/RosatiTraces/TateCharPolyStIffIsCharPoly.lean#L17-L17

import Mathlib
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RosatiNormLEOfStarNormLE
import Definitions.hex_7f.hex_99.Def_Development_AbelianVarietyTheory_PublishedTheorems_RosatiTraces_TateCharPolyStIffIsCharPoly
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.tateCharPolySt_iff : TateCharPolySt ↔ EndCharPolySt := by sorry
