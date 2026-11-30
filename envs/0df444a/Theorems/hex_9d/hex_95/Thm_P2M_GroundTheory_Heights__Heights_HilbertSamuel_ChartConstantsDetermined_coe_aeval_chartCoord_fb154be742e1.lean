-- Prove2me | Theorems.hex_9d.hex_95.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_coe_aeval_chartCoord_fb154be742e1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_coe_aeval_chartCoord_fb154be742e1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:13:09.372266+00:00
-- url     : https://prove2.me/theorems/9d955dd6-15b6-5efd-a9d6-c706bca10489
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Constants Determined coe aeval chart Coord fb154be742e1: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Constants Determined coe aeva
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Constants Determined coe aeval chart Coord fb154be742e1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Constants Determined coe aeval chart Coord fb154be742e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartConstantsDetermined.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartConstantsDetermined.lean#L43-L48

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_coe_aeval_chartCoord_fb154be742e1 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (f : MRing ι) :
    ((aeval (chartCoord F y c) f : ↥(chartRingZ y c ⊔ intsIn F Ω)) : Ω) =
      aeval (fun p => y p / y ⟨p.1, c p.1⟩) f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartConstantsDetermined».«coe_aeval_chartCoord» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_coe_aeval_chartCoord_fb154be742e1
