-- Prove2me | Theorems.hex_73.hex_d7.Thm_GlobalTheory_LeviOriginMargin_coeff_la
-- name    : GlobalTheory.LeviOriginMargin.coeff_la
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:30:50.13413+00:00
-- url     : https://prove2.me/theorems/73d777fb-e2de-5b4b-8977-c279c388370e
-- title:
--   Levi Origin Margin: coeff la
-- statement:
--   The Levi Origin Margin construction uses the coeff la property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviMarginOrthonormalChartOrigin.lean#L31-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviMarginOrthonormalChartOrigin.lean#L31-L72

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_e6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfC
import Definitions.hex_06.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfM
import Definitions.hex_94.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DifferentiableChart
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_81.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorAndDensityNearOneInFlagChart
import Definitions.hex_0d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramChartSubFormEntryLe
import Definitions.hex_05.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMarginOrthonormalChartOrigin
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.LeviOriginMargin
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.LeviOriginMargin.coeff_la {r : ℕ} (X : Data E r) (la : Wt X.Ψ r) (g : ℝ) (hp0 : 0 < X.p0) (hpr : X.p0 < r)
    (hg0 : 0 ≤ g)
    (h1 : ∀ τ (a b : Fin r), (b : ℕ) = a + 1 → (b : ℕ) ≠ X.p0 → g ≤ (la τ a : ℝ) - la τ b)
    (h2 : ∀ τ (a b : Fin r), (a : ℕ) = 0 → (b : ℕ) = r - 1 → g ≤ (la τ b : ℝ) - la τ a)
    (τ : X.Ψ) (a b : Fin r) (hab : b < a) :
    g ≤ sgn X.p0 a * sgn X.p0 b * ((la τ b : ℝ) - la τ a) := by sorry
