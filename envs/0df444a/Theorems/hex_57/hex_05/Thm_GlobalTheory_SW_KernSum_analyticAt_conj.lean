-- Prove2me | Theorems.hex_57.hex_05.Thm_GlobalTheory_SW_KernSum_analyticAt_conj
-- name    : GlobalTheory.SW.KernSum.analyticAt_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:48:36.19194+00:00
-- url     : https://prove2.me/theorems/57059001-efd9-4b83-a8a1-22125199cdc4
-- title:
--   Kern Sum: analytic At conj
-- statement:
--   The Kern Sum construction uses the analytic At conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PolyDerivConstMul.lean#L195-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PolyDerivConstMul.lean#L195-L198

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivConstMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate Real Topology
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSum
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {σ : Type}
variable [StarAddMonoid W] [StarModule ℂ W] [ContinuousStar W]

theorem GlobalTheory.SW.KernSum.analyticAt_conj {h : W → ℂ} (hh : ∀ p, AnalyticAt ℂ h p) (p : W) :
    AnalyticAt ℂ (fun w => conj (h (star w))) p := by sorry
