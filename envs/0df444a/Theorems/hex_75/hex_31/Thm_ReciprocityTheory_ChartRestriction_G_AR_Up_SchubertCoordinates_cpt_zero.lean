-- Prove2me | Theorems.hex_75.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_SchubertCoordinates_cpt_zero
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.SchubertCoordinates.cpt_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:47:35.692189+00:00
-- url     : https://prove2.me/theorems/7531f411-336f-4f31-a2eb-dce8a715d331
-- title:
--   Schubert Coordinates: cpt zero
-- statement:
--   The Schubert Coordinates construction uses the cpt zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/SCoordStatementPf.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/SCoordStatementPf.lean#L40-L44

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

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.SchubertCoordinates.cpt_zero (X : FD.Data E r) (x : Frame X.Ψ r) : cpt X x 0 = x := by sorry
