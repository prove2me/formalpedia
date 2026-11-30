-- Prove2me | Theorems.hex_90.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_coeff_it_stable
-- name    : ReciprocityTheory.ChartRestriction.G.LF.InvFun.coeff_it_stable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:56:54.138334+00:00
-- url     : https://prove2.me/theorems/907747f2-4db9-496c-95a7-7a7acdaee603
-- title:
--   Inv Fun: coeff it stable
-- statement:
--   The Inv Fun construction uses the coeff it stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L230-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L230-L238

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

theorem ReciprocityTheory.ChartRestriction.G.LF.InvFun.coeff_it_stable (n m : ℕ) (e : σ →₀ ℕ) (he : e.degree ≤ n) (i : σ) :
    coeff e (it φ L M (n + m) i) = coeff e (it φ L M n i) := by sorry
