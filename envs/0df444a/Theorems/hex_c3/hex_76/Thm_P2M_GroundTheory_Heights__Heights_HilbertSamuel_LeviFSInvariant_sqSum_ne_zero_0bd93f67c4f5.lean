-- Prove2me | Theorems.hex_c3.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_sqSum_ne_zero_0bd93f67c4f5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_sqSum_ne_zero_0bd93f67c4f5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:53:56.91616+00:00
-- url     : https://prove2.me/theorems/c376348b-f2b4-4bc7-89d5-2e04bc5c6bc0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant sq Sum ne zero 0bd93f67c4f5: P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant sq Sum ne zero 0bd93f67c4f5
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant sq Sum ne zero 0bd93f67c4f5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant sq Sum ne zero 0bd93f67c4f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviFSInvariant.lean#L144-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviFSInvariant.lean#L144-L147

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_sqSum_ne_zero_0bd93f67c4f5 {a : J → ℂ} (ha : a ≠ 0) : sqSum a ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LeviFSInvariant».«sqSum_ne_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_sqSum_ne_zero_0bd93f67c4f5
