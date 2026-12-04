-- Prove2me | Theorems.hex_5a.hex_8b.Thm_GlobalTheory_PositivityModel_point_values
-- name    : GlobalTheory.PositivityModel.point_values
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:28:13.37949+00:00
-- url     : https://prove2.me/theorems/5a8b32ae-97e0-5bc5-96fe-4bb79b7b8028
-- title:
--   Positivity Model: point values
-- statement:
--   The Positivity Model construction uses the point values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotHasNonzeroSecOfIsEmpty.lean#L70-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotHasNonzeroSecOfIsEmpty.lean#L70-L83

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory GlobalTheory.PositivityModel
variable {k : Type} [Field k] {X : Scheme.{0}} [Algebra k Γ(X, ⊤)] {H L N A : LB X}
open ProjSpace
variable (k) (D : ℕ)

theorem GlobalTheory.PositivityModel.point_values (n : ℤ) : IsNef k (lbZPow (O1 k 0) n) ∧ IsBig k (lbZPow (O1 k 0) n) ∧
    IsPsEff (lbZPow (O1 k 0) n) := by sorry
