-- Prove2me | Theorems.hex_4c.hex_f1.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_re_S
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.re_S
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:36:28.89915+00:00
-- url     : https://prove2.me/theorems/4cf1c93a-dd11-5423-85d9-e81e0b668f9d
-- title:
--   Col: re S
-- statement:
--   The Col construction uses the re S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/DifferentiableZeroModeLiftOf.lean#L21-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/DifferentiableZeroModeLiftOf.lean#L21-L33

import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Definitions.hex_f6.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_DifferentiableZeroModeLiftOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.re_S {ι : Type} [Fintype ι] {K : Submodule ℝ (EuclideanSpace ℂ ι)}
    (hK : ∀ a ∈ K, ∀ b ∈ K, (Hf a b).im = 0) (w : EuclideanSpace ℂ ι) :
    (S K w).re = ‖w‖ ^ 2 - ‖p2 K w‖ ^ 2 - 2 * ‖uc K w‖ ^ 2 := by sorry
