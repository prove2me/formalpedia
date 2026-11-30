-- Prove2me | Theorems.hex_74.hex_08.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_isOpen_blockNonzero_9f7c3deacefa
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_isOpen_blockNonzero_9f7c3deacefa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:20:33.02012+00:00
-- url     : https://prove2.me/theorems/7408dff1-5375-5c8b-bfbc-cada34c31c25
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight is Open block Nonzero 9f7c3deacefa: P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight is Open block Nonzero 9f7c3d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight is Open block Nonzero 9f7c3deacefa construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight is Open block Nonzero 9f7c3deacefa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEmbeddingWeight.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEmbeddingWeight.lean#L52-L55

import Mathlib
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingWeight
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_21.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEmbeddingWeight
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Set ComplexConjugate Manifold
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.EmbeddingWeight
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_isOpen_blockNonzero_9f7c3deacefa : IsOpen {z : (Σ k, ι k) → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«EmbeddingWeight».«isOpen_blockNonzero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_isOpen_blockNonzero_9f7c3deacefa
