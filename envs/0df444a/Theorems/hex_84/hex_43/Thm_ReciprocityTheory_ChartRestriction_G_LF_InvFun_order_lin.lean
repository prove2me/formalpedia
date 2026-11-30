-- Prove2me | Theorems.hex_84.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_order_lin
-- name    : ReciprocityTheory.ChartRestriction.G.LF.InvFun.order_lin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:51:14.929531+00:00
-- url     : https://prove2.me/theorems/84434612-5584-5ab7-a66b-2d549ab1b9e9
-- title:
--   Inv Fun: order lin
-- statement:
--   The Inv Fun construction uses the order lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L129-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L129-L135

import Mathlib
import Definitions.hex_6c.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_LinearFormDegree_InvFun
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
open MvPowerSeries
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.LF ReciprocityTheory.ChartRestriction.G.LF.InvFun
variable {σ R : Type} [CommRing R]
variable [Fintype σ] [DecidableEq σ]

theorem ReciprocityTheory.ChartRestriction.G.LF.InvFun.order_lin (A : Matrix σ σ R) (f : σ → MvPowerSeries σ R) (k : ℕ∞) (h : ∀ j, k ≤ (f j).order)
    (i : σ) : k ≤ (lin A f i).order := by sorry
