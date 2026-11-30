-- Prove2me | Theorems.hex_b6.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integrable_kernel_6c9cb51e51b8
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integrable_kernel_6c9cb51e51b8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:22:49.078652+00:00
-- url     : https://prove2.me/theorems/b6b3cf88-4efa-4327-9feb-9dc5ffc2c8e3
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integrable kernel 6c9cb51e51b8: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integrable kerne
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integrable kernel 6c9cb51e51b8 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integrable kernel 6c9cb51e51b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L35-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L35-L48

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integrable_kernel_6c9cb51e51b8 (h0 : ZonalBilinearFormula.Statement) :
    Integrable (fun p : Sphere2 × Sphere2 => kernelL ⟪(p.1 : E3), (p.2 : E3)⟫_ℝ) pairMeasure := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreConstantClosedForm».«integrable_kernel» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integrable_kernel_6c9cb51e51b8
