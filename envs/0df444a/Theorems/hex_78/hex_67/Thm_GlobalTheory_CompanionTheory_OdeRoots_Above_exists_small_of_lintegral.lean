-- Prove2me | Theorems.hex_78.hex_67.Thm_GlobalTheory_CompanionTheory_OdeRoots_Above_exists_small_of_lintegral
-- name    : GlobalTheory.CompanionTheory.OdeRoots.Above.exists_small_of_lintegral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:56:38.93416+00:00
-- url     : https://prove2.me/theorems/7867b134-b96a-5a45-9b63-6dfb246f29a4
-- title:
--   Above: exists small of lintegral
-- statement:
--   The Above construction uses the exists small of lintegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NilpotentOdeSecond.lean#L34-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NilpotentOdeSecond.lean#L34-L50

import Mathlib
import Definitions.hex_0f.hex_bf.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_RightRule
import Definitions.hex_e3.hex_36.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentOdeSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OdeRoots GlobalTheory.CompanionTheory.OdeRoots.Above

theorem GlobalTheory.CompanionTheory.OdeRoots.Above.exists_small_of_lintegral (W : ℝ → ℝ)
    (hW : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (W t)) < ⊤) (T₀ : ℝ) (hT₀ : 0 ≤ T₀)
    (ε : ℝ) (hε : 0 < ε) : ∃ T, T₀ ≤ T ∧ W T < ε := by sorry
