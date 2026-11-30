-- Prove2me | Theorems.hex_56.hex_23.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_fst_88c3d471033e
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_fst_88c3d471033e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:15:50.914134+00:00
-- url     : https://prove2.me/theorems/562325d2-f92d-5565-88ff-6275126f8c7c
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integral fst 88c3d471033e: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integral fst 88c3d471
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integral fst 88c3d471033e construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integral fst 88c3d471033e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L104-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L104-L113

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_fst_88c3d471033e (g : MvPolynomial (Fin 2) ℝ) (y : ℝ) :
    ∫ x in (-1 : ℝ)..1, eval ![x, y] g =
      ∑ d ∈ g.support, g.coeff d * (∫ x in (-1 : ℝ)..1, x ^ d 0) * y ^ d 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreConstantClosedForm».«integral_fst» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_fst_88c3d471033e
