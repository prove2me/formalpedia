-- Prove2me | Theorems.hex_6c.hex_a9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_SchubertCoordinates_isOpen_dom
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.SchubertCoordinates.isOpen_dom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:09:48.080468+00:00
-- url     : https://prove2.me/theorems/6ca93ab3-7d8b-4bc2-8307-4aabb41909c8
-- title:
--   Schubert Coordinates: is Open dom
-- statement:
--   The Schubert Coordinates construction uses the is Open dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/SCoordStatementPf.lean#L55-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/SCoordStatementPf.lean#L55-L69

import Definitions.hex_d9.hex_e2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_Bridge
import Definitions.hex_12.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfG
import Definitions.hex_bf.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField ReciprocityTheory.ChartRestriction.G.T0 ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates
noncomputable section
open ReciprocityTheory.ChartRestriction.G.AR.Up.SchubertCoordinates
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.SchubertCoordinates.isOpen_dom (X : FD.Data E r) : IsOpen X.dom := by sorry
