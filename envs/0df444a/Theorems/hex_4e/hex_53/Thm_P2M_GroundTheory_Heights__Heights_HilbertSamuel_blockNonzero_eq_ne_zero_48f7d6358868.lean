-- Prove2me | Theorems.hex_4e.hex_53.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_blockNonzero_eq_ne_zero_48f7d6358868
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_blockNonzero_eq_ne_zero_48f7d6358868
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:26:39.271436+00:00
-- url     : https://prove2.me/theorems/4e53d1e4-739d-5995-9c37-e893545d71e8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel block Nonzero eq ne zero 48f7d6358868: P2 M Ground Theory Heights  Heights Hilbert Samuel block Nonzero eq ne zero 48f7d6358868
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel block Nonzero eq ne zero 48f7d6358868 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel block Nonzero eq ne zero 48f7d6358868 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EvalEqZeroOfAevalEqZero.lean#L88-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EvalEqZeroOfAevalEqZero.lean#L88-L99

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_2c.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsConeAnalyticSubset
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_blockNonzero_eq_ne_zero_48f7d6358868 :
    {z : Ix κ → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} = {z | z ≠ 0} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«blockNonzero_eq_ne_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_blockNonzero_eq_ne_zero_48f7d6358868
