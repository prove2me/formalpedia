-- Prove2me | Theorems.hex_da.hex_71.Thm_GlobalTheory_SS_ProjLinePlaces_pullPow_triv
-- name    : GlobalTheory.SS.ProjLinePlaces.pullPow_triv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:09:38.615113+00:00
-- url     : https://prove2.me/theorems/da716e4b-7eb9-55f2-ba00-e07195262b64
-- title:
--   Proj Line Places: pull Pow triv
-- statement:
--   The Proj Line Places construction uses the pull Pow triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NotFrobGUnitRat.lean#L149-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NotFrobGUnitRat.lean#L149-L150

import Mathlib
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_16.hex_36.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotFrobGUnitRat
import Theorems.hex_77.hex_87.Thm_GlobalTheory_SS_pullPow_triv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.ProjLinePlaces
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw IsDedekindDomain Polynomial WithZero
open scoped Classical
variable (k : Type) [Field k]

theorem GlobalTheory.SS.ProjLinePlaces.pullPow_triv {X : Scheme.{0}} (F : X ⟶ X) (q : ℤ) : PullPow F (Inh.trivLB X) q := by sorry
