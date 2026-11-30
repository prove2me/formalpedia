-- Prove2me | Theorems.hex_a3.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_bilinear_extended_b16cf61456db
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_bilinear_extended_b16cf61456db
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:15:48.541944+00:00
-- url     : https://prove2.me/theorems/a3a836cb-fd0a-5175-9f11-59ade0214dc8
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form bilinear extended b16cf61456db: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form bilinear extende
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form bilinear extended b16cf61456db construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form bilinear extended b16cf61456db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L239-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L239-L252

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_8f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreConstantClosedForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_bilinear_extended_b16cf61456db (h0 : ZonalBilinearFormula.Statement) (g : MvPolynomial (Fin 2) ℝ) :
    ∫ p, kernelL ⟪(p.1 : E3), (p.2 : E3)⟫_ℝ * eval ![height p.1, height p.2] g ∂pairMeasure =
      -(1 / 2) * squareMean g - (1 / 4) * ∫ c in (-1 : ℝ)..1, doublyCentred g c / (1 - c ^ 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreConstantClosedForm».«bilinear_extended» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_bilinear_extended_b16cf61456db
