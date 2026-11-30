-- Prove2me | Theorems.hex_d0.hex_83.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_herm_smul_right_c7df6f398f8b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_herm_smul_right_c7df6f398f8b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:06.652216+00:00
-- url     : https://prove2.me/theorems/d0836369-ac64-5c87-8224-443e9116907d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant herm smul right c7df6f398f8b: P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant herm smul right c7df6f398f8b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant herm smul right c7df6f398f8b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant herm smul right c7df6f398f8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviFSInvariant.lean#L140-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviFSInvariant.lean#L140-L142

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_herm_smul_right_c7df6f398f8b (c : ℂ) (a b : J → ℂ) : herm a (c • b) = c * herm a b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LeviFSInvariant».«herm_smul_right» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_herm_smul_right_c7df6f398f8b
