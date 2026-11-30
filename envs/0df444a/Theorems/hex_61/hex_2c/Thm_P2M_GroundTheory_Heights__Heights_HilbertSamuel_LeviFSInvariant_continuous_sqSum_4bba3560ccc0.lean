-- Prove2me | Theorems.hex_61.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_continuous_sqSum_4bba3560ccc0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_continuous_sqSum_4bba3560ccc0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:54:06.68387+00:00
-- url     : https://prove2.me/theorems/612c3279-a6b0-5e22-96af-09c023b04932
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant continuous sq Sum 4bba3560ccc0: P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant continuous sq Sum 4bba3560ccc0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant continuous sq Sum 4bba3560ccc0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant continuous sq Sum 4bba3560ccc0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviFSInvariant.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviFSInvariant.lean#L34-L36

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_continuous_sqSum_4bba3560ccc0 : Continuous (sqSum : (J → ℂ) → ℝ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LeviFSInvariant».«continuous_sqSum» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_continuous_sqSum_4bba3560ccc0
