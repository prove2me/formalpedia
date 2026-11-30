-- Prove2me | Theorems.hex_d8.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_tproj_oqm
-- name    : ReciprocityTheory.ChartRestriction.G.I2.DimB.tproj_oqm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T10:27:57.493539+00:00
-- url     : https://prove2.me/theorems/d843d7ab-24b0-4499-91bb-3a0bd741adee
-- title:
--   Dim B: tproj oqm
-- statement:
--   The Dim B construction uses the tproj oqm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ContinuousRl.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ContinuousRl.lean#L28-L29

import Mathlib
import Definitions.hex_9f.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContinuousRl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Complex
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.I2.DimB
variable {k : ℕ}
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2.DimB._p2m_local_instance_697ec7c02f_11
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2.DimB._p2m_local_instance_697ec7c02f_13
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2.DimB._p2m_local_instance_697ec7c02f_16

theorem ReciprocityTheory.ChartRestriction.G.I2.DimB.tproj_oqm : IsOpenQuotientMap (tproj (k := k)) := by sorry
