-- Prove2me | Theorems.hex_b4.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_hasFDerivAt_eval
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.hasFDerivAt_eval
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:25:35.930909+00:00
-- url     : https://prove2.me/theorems/b42d12a9-3a16-451b-bbc1-8c5ffe23ea0e
-- title:
--   Tor: has FDeriv At eval
-- statement:
--   The Tor construction uses the has FDeriv At eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/AnChart.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/AnChart.lean#L9-L19

import Mathlib
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open MvPolynomial

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.hasFDerivAt_eval {I : Type} [Fintype I] [DecidableEq I] (p : MvPolynomial I ℂ) (x : I → ℂ) :
    HasFDerivAt (fun x => eval x p) (∑ i, eval x (pderiv i p) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) i) x := by sorry
