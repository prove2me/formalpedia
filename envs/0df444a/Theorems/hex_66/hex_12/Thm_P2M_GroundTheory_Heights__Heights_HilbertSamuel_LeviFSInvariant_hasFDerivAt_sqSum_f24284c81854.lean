-- Prove2me | Theorems.hex_66.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_hasFDerivAt_sqSum_f24284c81854
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_hasFDerivAt_sqSum_f24284c81854
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:54:24.320436+00:00
-- url     : https://prove2.me/theorems/6612275f-7505-5e42-a076-1647354b7fe3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant has FDeriv At sq Sum f24284c81854: P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant has FDeriv At sq Sum f24284c8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant has FDeriv At sq Sum f24284c81854 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant has FDeriv At sq Sum f24284c81854 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviFSInvariant.lean#L38-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviFSInvariant.lean#L38-L50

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_hasFDerivAt_sqSum_f24284c81854 (z : J → ℂ) : HasFDerivAt sqSum ((2 : ℝ) • reInner z) z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LeviFSInvariant».«hasFDerivAt_sqSum» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_hasFDerivAt_sqSum_f24284c81854
