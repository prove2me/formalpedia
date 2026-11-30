-- Prove2me | Theorems.hex_75.hex_80.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_eval_pointOf_03f56d8357eb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_eval_pointOf_03f56d8357eb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:13:10.037843+00:00
-- url     : https://prove2.me/theorems/75802858-c9b5-574e-86b4-75878d842149
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Constants Determined eval point Of 03f56d8357eb: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Constants Determined eval point Of 03
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Constants Determined eval point Of 03f56d8357eb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Constants Determined eval point Of 03f56d8357eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartConstantsDetermined.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartConstantsDetermined.lean#L50-L57

import Mathlib
import Definitions.hex_52.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartConstantsDetermined
import Definitions.hex_01.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartConstantsDetermined
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry NumberField
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartConstantsDetermined
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (F : Type) [Field F] [NumberField F] [Algebra F Ω]
variable {F}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_eval_pointOf_03f56d8357eb (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (w : ↥(chartRingZ y c ⊔ intsIn F Ω) →+* ℂ)
    (f : MRing ι) :
    eval (pointOf y c w) (map (Int.castRingHom ℂ) f) = w (aeval (chartCoord F y c) f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartConstantsDetermined».«eval_pointOf» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_eval_pointOf_03f56d8357eb
