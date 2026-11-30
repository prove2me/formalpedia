-- Prove2me | Theorems.hex_b2.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_order_it_step
-- name    : ReciprocityTheory.ChartRestriction.G.LF.InvFun.order_it_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:57:43.761449+00:00
-- url     : https://prove2.me/theorems/b217c8bb-dbdf-470e-8b18-b2683d405c4f
-- title:
--   Inv Fun: order it step
-- statement:
--   The Inv Fun construction uses the order it step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L212-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L212-L227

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
variable [Fintype σ] [DecidableEq σ] (φ : σ → MvPowerSeries σ R) (L M : Matrix σ σ R)
  (hnl : ∀ i, 2 ≤ (nl φ L i).order)
include hnl

theorem ReciprocityTheory.ChartRestriction.G.LF.InvFun.order_it_step (n : ℕ) (i : σ) : ((n + 1 : ℕ) : ℕ∞) ≤ (it φ L M (n + 1) i - it φ L M n i).order := by sorry
