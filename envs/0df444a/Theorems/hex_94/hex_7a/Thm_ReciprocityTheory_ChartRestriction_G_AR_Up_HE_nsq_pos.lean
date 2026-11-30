-- Prove2me | Theorems.hex_94.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_nsq_pos
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.HE.nsq_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:38:13.879066+00:00
-- url     : https://prove2.me/theorems/947a2014-94d7-52f5-a29a-26b309e01e5e
-- title:
--   HE: nsq pos
-- statement:
--   The HE construction uses the nsq pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/InterpStatementPfG.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/InterpStatementPfG.lean#L29-L33

import Definitions.hex_9d.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfF
import Definitions.hex_88.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Filter Complex
open scoped ContDiff ComplexConjugate
noncomputable section
variable {n : ℕ} {U : Set (V n)}

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.HE.nsq_pos {s : Fin n → V n → ℂ} {y : V n} {k : Fin n} (h : s k y ≠ 0) : 0 < nsq s y := by sorry
