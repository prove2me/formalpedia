-- Prove2me | Theorems.hex_b0.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_liesOver_pointOf_2ba59d251bc1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_liesOver_pointOf_2ba59d251bc1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:18:54.146228+00:00
-- url     : https://prove2.me/theorems/b01ce4fc-464d-5a71-ac3a-594844f441bf
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Constants Determined lies Over point Of 2ba59d251bc1: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Constants Determined lies Over p
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Constants Determined lies Over point Of 2ba59d251bc1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Constants Determined lies Over point Of 2ba59d251bc1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartConstantsDetermined.lean#L84-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartConstantsDetermined.lean#L84-L97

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_liesOver_pointOf_2ba59d251bc1 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (w : ↥(chartRingZ y c ⊔ intsIn F Ω) →+* ℂ) :
    LiesOver y (IsFractionRing.lift (K := F) (intsMap_injective w)) (pointOf y c w) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartConstantsDetermined».«liesOver_pointOf» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_liesOver_pointOf_2ba59d251bc1
