-- Prove2me | Theorems.hex_91.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_Pm_per
-- name    : ReciprocityTheory.ChartRestriction.G.I2.DimB.Pm_per
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T10:27:22.133242+00:00
-- url     : https://prove2.me/theorems/91c871c7-f216-40d3-a9a1-75a2773bdb1a
-- title:
--   Dim B: Pm per
-- statement:
--   The Dim B construction uses the Pm per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ContinuousRl.lean#L265-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ContinuousRl.lean#L265-L266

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

theorem ReciprocityTheory.ChartRestriction.G.I2.DimB.Pm_per (h : (Fin k → ℂ) → ℂ) (hp : IPer h) (m : Fin k → ℤ) : IPer (Pm h m) := by sorry
