-- Prove2me | Theorems.hex_cc.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_I2_ChA_Zs_self
-- name    : ReciprocityTheory.ChartRestriction.G.I2.ChA.Zs_self
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:04:06.931157+00:00
-- url     : https://prove2.me/theorems/cc4f44fe-dba5-5413-bc1d-0f6748066d9e
-- title:
--   Ch A: Zs self
-- statement:
--   The Ch A construction uses the Zs self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/PrjMemOfSpan.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/PrjMemOfSpan.lean#L16-L20

import Definitions.hex_16.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ActOmegaExpand
import Definitions.hex_b0.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PrjMemOfSpan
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
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ChA

theorem ReciprocityTheory.ChartRestriction.G.I2.ChA.Zs_self {dim : (E →+* ℂ) → ℕ} (L I : Submodule ℤ (Vsp dim)) {μ : ℝ} {y : Vsp dim}
    (hy : y ∈ Xg L I) (hμ : ‖y‖ ≤ μ) : y ∈ Zs L I μ := by sorry
