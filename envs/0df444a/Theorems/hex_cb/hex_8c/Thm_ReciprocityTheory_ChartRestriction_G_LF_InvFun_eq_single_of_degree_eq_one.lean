-- Prove2me | Theorems.hex_cb.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_eq_single_of_degree_eq_one
-- name    : ReciprocityTheory.ChartRestriction.G.LF.InvFun.eq_single_of_degree_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:57:09.98658+00:00
-- url     : https://prove2.me/theorems/cb8cf999-1816-4852-9784-36c1014c5262
-- title:
--   Inv Fun: eq single of degree eq one
-- statement:
--   The Inv Fun construction uses the eq single of degree eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L107-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L107-L120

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

theorem ReciprocityTheory.ChartRestriction.G.LF.InvFun.eq_single_of_degree_eq_one {e : σ →₀ ℕ} (h : e.degree = 1) : ∃ j, e = Finsupp.single j 1 := by sorry
