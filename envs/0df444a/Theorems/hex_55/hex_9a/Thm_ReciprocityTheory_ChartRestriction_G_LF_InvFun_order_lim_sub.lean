-- Prove2me | Theorems.hex_55.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_order_lim_sub
-- name    : ReciprocityTheory.ChartRestriction.G.LF.InvFun.order_lim_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:57:39.951197+00:00
-- url     : https://prove2.me/theorems/559a6e68-5bc5-4117-999e-f2df822c972e
-- title:
--   Inv Fun: order lim sub
-- statement:
--   The Inv Fun construction uses the order lim sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L245-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L245-L252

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

theorem ReciprocityTheory.ChartRestriction.G.LF.InvFun.order_lim_sub (n : ℕ) (i : σ) : ((n + 1 : ℕ) : ℕ∞) ≤ (lim φ L M i - it φ L M n i).order := by sorry
