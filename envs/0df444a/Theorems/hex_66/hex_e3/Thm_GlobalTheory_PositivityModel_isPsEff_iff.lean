-- Prove2me | Theorems.hex_66.hex_e3.Thm_GlobalTheory_PositivityModel_isPsEff_iff
-- name    : GlobalTheory.PositivityModel.isPsEff_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:30:57.618479+00:00
-- url     : https://prove2.me/theorems/66e3da66-7777-5988-b215-c8b3724a35bc
-- title:
--   Positivity Model: is Ps Eff iff
-- statement:
--   The Positivity Model construction uses the is Ps Eff iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotHasNonzeroSecOfIsEmpty.lean#L85-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotHasNonzeroSecOfIsEmpty.lean#L85-L102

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

theorem GlobalTheory.PositivityModel.isPsEff_iff (n : ℤ) : IsPsEff (lbZPow (O1 k (D + 1)) n) ↔ 0 ≤ n := by sorry
