-- Prove2me | Theorems.hex_cc.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_zero_right
-- name    : ReciprocityTheory.ChartRestriction.G.I2.actE_zero_right
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:43:22.944869+00:00
-- url     : https://prove2.me/theorems/cca64ae0-eff4-404e-b1ec-d57a9826bf1d
-- title:
--   I2: act E zero right
-- statement:
--   The I2 construction uses the act E zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ActEMemSpanOmega.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ActEMemSpanOmega.lean#L36-L38

import Definitions.hex_e6.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitA
import Definitions.hex_a7.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ActEMemSpanOmega
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
open scoped InnerProductSpace
noncomputable section
variable {E : Type} [Field E] [NumberField E]
variable {dim : (E →+* ℂ) → ℕ}

theorem ReciprocityTheory.ChartRestriction.G.I2.actE_zero_right (β : E) : actE β (0 : Vsp dim) = 0 := by sorry
