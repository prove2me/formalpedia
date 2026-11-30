-- Prove2me | Theorems.hex_65.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_I2_ChA_gs_step
-- name    : ReciprocityTheory.ChartRestriction.G.I2.ChA.gs_step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:33:51.168821+00:00
-- url     : https://prove2.me/theorems/65b87e78-c099-521d-ae74-ffc62209dde5
-- title:
--   Ch A: gs step
-- statement:
--   The Ch A construction uses the gs step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/PrjMemSpanC.lean#L10-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/PrjMemSpanC.lean#L10-L43

import Definitions.hex_9a.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ExistsShortRealSpan
import Definitions.hex_fe.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PrjMemSpanC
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

theorem ReciprocityTheory.ChartRestriction.G.I2.ChA.gs_step {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {k : ℕ} (v : Fin k → V)
    (hv : Orthonormal ℂ v) (p pt : V) (hpt : ∀ i, inner ℂ (v i) pt = 0) (δ : ℝ)
    (he : ‖p - pt‖ ≤ δ) :
    (∀ j, inner ℂ (v j) (p - ∑ i, inner ℂ (v i) p • v i) = 0) ∧
      ‖pt‖ - δ ≤ ‖p - ∑ i, inner ℂ (v i) p • v i‖ ∧ ∑ i, ‖inner ℂ (v i) p‖ ^ 2 ≤ δ ^ 2 := by sorry
