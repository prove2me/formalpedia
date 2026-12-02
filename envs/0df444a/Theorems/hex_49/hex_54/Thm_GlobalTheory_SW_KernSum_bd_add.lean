-- Prove2me | Theorems.hex_49.hex_54.Thm_GlobalTheory_SW_KernSum_bd_add
-- name    : GlobalTheory.SW.KernSum.bd_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:44:38.287617+00:00
-- url     : https://prove2.me/theorems/4954a52b-b180-53af-a3bf-7aefb802385a
-- title:
--   Kern Sum: bd add
-- statement:
--   The Kern Sum construction uses the bd add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PolyDerivConstMul.lean#L144-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PolyDerivConstMul.lean#L144-L153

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
omit [FiniteDimensional ℂ W]

theorem GlobalTheory.SW.KernSum.bd_add (P Q : MvPolynomial σ ℂ) (u : σ → W) {F G : W × W → ℂ}
    (hF : ∀ p, AnalyticAt ℂ F p) (hG : ∀ p, AnalyticAt ℂ G p) :
    bd P Q u (fun p => F p + G p) = bd P Q u F + bd P Q u G := by sorry
