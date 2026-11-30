-- Prove2me | Theorems.hex_76.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_coeff_lim_single
-- name    : ReciprocityTheory.ChartRestriction.G.LF.InvFun.coeff_lim_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:56:55.445745+00:00
-- url     : https://prove2.me/theorems/761365ca-b97d-435e-9444-665527429dd8
-- title:
--   Inv Fun: coeff lim single
-- statement:
--   The Inv Fun construction uses the coeff lim single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L291-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean#L291-L304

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

theorem ReciprocityTheory.ChartRestriction.G.LF.InvFun.coeff_lim_single (φ : σ → MvPowerSeries σ R) (L M : Matrix σ σ R) (hnl : ∀ i, 2 ≤ (nl φ L i).order)
    (i j : σ) : coeff (Finsupp.single j 1) (lim φ L M i) = M i j := by sorry
