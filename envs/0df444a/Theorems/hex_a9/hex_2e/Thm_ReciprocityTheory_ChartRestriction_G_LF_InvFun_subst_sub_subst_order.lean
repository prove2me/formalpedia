-- Prove2me | Theorems.hex_a9.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_subst_sub_subst_order
-- name    : ReciprocityTheory.ChartRestriction.G.LF.InvFun.subst_sub_subst_order
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:49:40.830677+00:00
-- url     : https://prove2.me/theorems/a92e4766-a5d4-4c1e-96a0-9f1f2245cba9
-- title:
--   Inv Fun: subst sub subst order
-- statement:
--   The Inv Fun construction uses the subst sub subst order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L73-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L73-L105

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

theorem ReciprocityTheory.ChartRestriction.G.LF.InvFun.subst_sub_subst_order [Finite σ] (a b : σ → MvPowerSeries σ R)
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) (k : ℕ)
    (hab : ∀ i, (k : ℕ∞) ≤ (a i - b i).order) (N : MvPowerSeries σ R) (hN : 2 ≤ N.order) :
    ((k + 1 : ℕ) : ℕ∞) ≤ (subst a N - subst b N).order := by sorry
