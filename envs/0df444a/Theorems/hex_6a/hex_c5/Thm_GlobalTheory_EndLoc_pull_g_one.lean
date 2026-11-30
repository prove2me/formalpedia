-- Prove2me | Theorems.hex_6a.hex_c5.Thm_GlobalTheory_EndLoc_pull_g_one
-- name    : GlobalTheory.EndLoc.pull_g_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:59:55.970561+00:00
-- url     : https://prove2.me/theorems/6ac5f5f2-f828-4504-822e-f9db2aaa9bf6
-- title:
--   End Loc: pull g one
-- statement:
--   The End Loc construction uses the pull g one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NonemptyHomFixRepTrivial.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NonemptyHomFixRepTrivial.lean#L78-L84

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.EndLoc
variable {S : Scheme.{0}}
attribute [instance] HomFixRep.grpA HomFixRep.grpB

theorem GlobalTheory.EndLoc.pull_g_one {X Y : Scheme.{0}} (L : LB X) (h : ∀ i j, L.g i j = 1) (f : Y ⟶ X) (i j) :
    (L.pull f).g i j = 1 := by sorry
