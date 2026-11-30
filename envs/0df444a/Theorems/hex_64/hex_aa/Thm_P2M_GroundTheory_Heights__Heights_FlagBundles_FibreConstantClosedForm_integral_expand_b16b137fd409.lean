-- Prove2me | Theorems.hex_64.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_expand_b16b137fd409
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_expand_b16b137fd409
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:15:52.974239+00:00
-- url     : https://prove2.me/theorems/64aa26cd-0a4e-5bcd-89a0-58feef6fdde4
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integral expand b16b137fd409: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integral expand b1
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integral expand b16b137fd409 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integral expand b16b137fd409 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L73-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L73-L87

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_expand_b16b137fd409 (h0 : ZonalBilinearFormula.Statement) (g : MvPolynomial (Fin 2) ℝ) :
    ∫ p, kernelL ⟪(p.1 : E3), (p.2 : E3)⟫_ℝ * eval ![height p.1, height p.2] g ∂pairMeasure =
      ∑ d ∈ g.support, g.coeff d * ∫ p, kernelL ⟪(p.1 : E3), (p.2 : E3)⟫_ℝ *
        (height p.1 ^ d 0 * height p.2 ^ d 1) ∂pairMeasure := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreConstantClosedForm».«integral_expand» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_expand_b16b137fd409
