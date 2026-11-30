-- Prove2me | Theorems.hex_a0.hex_cd.Thm_GlobalTheory_PicGlue_whiskerLeft_eq_lift
-- name    : GlobalTheory.PicGlue.whiskerLeft_eq_lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:10:27.466566+00:00
-- url     : https://prove2.me/theorems/a0cdb2fc-5ecb-516d-8601-9c8aa2beff9c
-- title:
--   Pic Glue: whisker Left eq lift
-- statement:
--   The Pic Glue construction uses the whisker Left eq lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/WhiskerLeftEqLift.lean#L83-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/WhiskerLeftEqLift.lean#L83-L84

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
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
open GlobalTheory GlobalTheory.PicGlue
variable {X Y : Scheme.{0}}
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
variable {A}
omit [GrpObj A]

theorem GlobalTheory.PicGlue.whiskerLeft_eq_lift {T T' : Over S} (u : T' ⟶ T) : A ◁ u = lift (fst A T') (snd A T' ≫ u) := by sorry
