-- Prove2me | Theorems.hex_5c.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_lin_sub
-- name    : ReciprocityTheory.ChartRestriction.G.LF.InvFun.lin_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:51:26.493682+00:00
-- url     : https://prove2.me/theorems/5cad9bef-c25f-4305-8eb4-8357075cdec7
-- title:
--   Inv Fun: lin sub
-- statement:
--   The Inv Fun construction uses the lin sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L137-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L137-L139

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

theorem ReciprocityTheory.ChartRestriction.G.LF.InvFun.lin_sub (A : Matrix σ σ R) (f g : σ → MvPowerSeries σ R) (i : σ) :
    lin A f i - lin A g i = lin A (fun j => f j - g j) i := by sorry
