-- Prove2me | Theorems.hex_56.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_fderiv_fderiv_phi_b5d54352711f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_fderiv_fderiv_phi_b5d54352711f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:54:06.627119+00:00
-- url     : https://prove2.me/theorems/56cc137f-d255-5c2b-a6d7-edb4d6e0cab3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant fderiv fderiv phi b5d54352711f: P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant fderiv fderiv phi b5d54352711f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant fderiv fderiv phi b5d54352711f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant fderiv fderiv phi b5d54352711f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviFSInvariant.lean#L68-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviFSInvariant.lean#L68-L94

import Mathlib
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_4e.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLeviFSInvariant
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
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.LeviFSInvariant
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_fderiv_fderiv_phi_b5d54352711f {z : J → ℂ} (hz : sqSum z ≠ 0) (u : J → ℂ) :
    fderiv ℝ (fderiv ℝ phi) z u u =
      sqSum u / sqSum z - 2 * reInner z u ^ 2 / sqSum z ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LeviFSInvariant».«fderiv_fderiv_phi» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_fderiv_fderiv_phi_b5d54352711f
