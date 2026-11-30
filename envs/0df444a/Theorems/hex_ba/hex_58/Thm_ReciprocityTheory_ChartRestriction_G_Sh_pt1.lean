-- Prove2me | Theorems.hex_ba.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_Sh_pt1
-- name    : ReciprocityTheory.ChartRestriction.G.Sh.pt1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T14:14:30.423811+00:00
-- url     : https://prove2.me/theorems/ba58793c-2191-4690-b566-855edcf2c916
-- title:
--   Sh: pt1
-- statement:
--   The Sh construction uses the pt1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/WeightedSumBounds/TypicalCurveStructureConstants.lean#L89-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/WeightedSumBounds/TypicalCurveStructureConstants.lean#L89-L91

import Mathlib
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_4a.hex_0a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_NsmulCoprimeBijectiveCurves
import Definitions.hex_7c.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtBasisMapGood
import Definitions.hex_ba.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_TypicalCurveStructureConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Sh
open MvPowerSeries ReciprocityTheory.PGsh
noncomputable section

theorem ReciprocityTheory.ChartRestriction.G.Sh.pt1 : CoprimeMultiplicationBijective := by sorry
