-- Prove2me | Theorems.hex_6a.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_reInner_apply_02b92217b0c9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_reInner_apply_02b92217b0c9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:54:06.667681+00:00
-- url     : https://prove2.me/theorems/6ac530e6-92f7-5048-a4a1-5e5c6a793ed0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant re Inner apply 02b92217b0c9: P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant re Inner apply 02b92217b0c9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant re Inner apply 02b92217b0c9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant re Inner apply 02b92217b0c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviFSInvariant.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviFSInvariant.lean#L21-L23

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_reInner_apply_02b92217b0c9 (a b : J → ℂ) :
    reInner a b = ∑ p, ((a p).re * (b p).re + (a p).im * (b p).im) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LeviFSInvariant».«reInner_apply» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_reInner_apply_02b92217b0c9
