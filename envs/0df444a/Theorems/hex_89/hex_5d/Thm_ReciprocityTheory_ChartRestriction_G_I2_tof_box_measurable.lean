-- Prove2me | Theorems.hex_89.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_I2_tof_box_measurable
-- name    : ReciprocityTheory.ChartRestriction.G.I2.tof_box_measurable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:13:41.714375+00:00
-- url     : https://prove2.me/theorems/895da6e0-bc56-54b3-ba6e-b78f3fe0ff48
-- title:
--   I2: tof box measurable
-- statement:
--   The I2 construction uses the tof box measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/TofTorMkCIsQuotientMap.lean#L89-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/TofTorMkCIsQuotientMap.lean#L89-L93

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex UnitAddTorus Topology
noncomputable section
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_9
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_10
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_12

theorem ReciprocityTheory.ChartRestriction.G.I2.tof_box_measurable (d : ℕ) : MeasurableSet {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by sorry
