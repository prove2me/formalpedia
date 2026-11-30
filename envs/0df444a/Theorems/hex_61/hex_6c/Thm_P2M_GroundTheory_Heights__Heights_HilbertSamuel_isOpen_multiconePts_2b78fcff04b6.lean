-- Prove2me | Theorems.hex_61.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isOpen_multiconePts_2b78fcff04b6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_isOpen_multiconePts_2b78fcff04b6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:40:46.854078+00:00
-- url     : https://prove2.me/theorems/616cac4e-b72e-58d5-88de-43d1fe9dda1f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel is Open multicone Pts 2b78fcff04b6: P2 M Ground Theory Heights  Heights Hilbert Samuel is Open multicone Pts 2b78fcff04b6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel is Open multicone Pts 2b78fcff04b6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel is Open multicone Pts 2b78fcff04b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwistMetric.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwistMetric.lean#L11-L17

import Mathlib
import Definitions.hex_13.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwistMetric
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingWeight
import Definitions.hex_89.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwistIntersectionAnyDegree
import Definitions.hex_52.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwistMetric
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory NumberField Filter Topology

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_isOpen_multiconePts_2b78fcff04b6 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] :
    IsOpen {z : (Σ k, ι k) → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«isOpen_multiconePts» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_isOpen_multiconePts_2b78fcff04b6
