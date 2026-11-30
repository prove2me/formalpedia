-- Prove2me | Theorems.hex_5f.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isSmoothHerm_constShift_dc5649ca9076
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_isSmoothHerm_constShift_dc5649ca9076
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:17:05.966923+00:00
-- url     : https://prove2.me/theorems/5f7a9ad8-8658-5b48-88c9-a396f8cac0fb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel is Smooth Herm const Shift dc5649ca9076: P2 M Ground Theory Heights  Heights Hilbert Samuel is Smooth Herm const Shift dc5649ca9076
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel is Smooth Herm const Shift dc5649ca9076 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel is Smooth Herm const Shift dc5649ca9076 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsSemipositiveRelConstShift.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsSemipositiveRelConstShift.lean#L25-L30

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_dd.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelConstShift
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_isSmoothHerm_constShift_dc5649ca9076 {A : HermLine ι} (hA : IsSmoothHerm A) (η : ℝ) :
    IsSmoothHerm (HermLine.constShift A η) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«isSmoothHerm_constShift» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_isSmoothHerm_constShift_dc5649ca9076
