-- Prove2me | Theorems.hex_d2.hex_af.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_aeval_chart_eq_zero_e216d25e6337
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_aeval_chart_eq_zero_e216d25e6337
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:18:52.635276+00:00
-- url     : https://prove2.me/theorems/d2afeb81-5a37-5565-8d95-4fe0a5c2dcfc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Constants Determined aeval chart eq zero e216d25e6337: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Constants Determined aeval char
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Constants Determined aeval chart eq zero e216d25e6337 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Constants Determined aeval chart eq zero e216d25e6337 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartConstantsDetermined.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartConstantsDetermined.lean#L29-L31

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_aeval_chart_eq_zero_e216d25e6337 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) {f : MRing ι} (hf : f ∈ mCoordIdeal y) :
    aeval (fun p => y p / y ⟨p.1, c p.1⟩) f = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartConstantsDetermined».«aeval_chart_eq_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_aeval_chart_eq_zero_e216d25e6337
