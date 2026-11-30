-- Prove2me | Theorems.hex_d1.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_conjVec_mem_blockNonzero_a81e138086ce
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_conjVec_mem_blockNonzero_a81e138086ce
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:14:54.418758+00:00
-- url     : https://prove2.me/theorems/d11f960a-4ba5-52cb-a733-022c569044cf
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight conj Vec mem block Nonzero a81e138086ce: P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight conj Vec mem block Nonz
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight conj Vec mem block Nonzero a81e138086ce construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight conj Vec mem block Nonzero a81e138086ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEmbeddingWeight.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEmbeddingWeight.lean#L57-L60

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_conjVec_mem_blockNonzero_a81e138086ce {z : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) :
    ∀ k, ∃ i, conjVec z ⟨k, i⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«EmbeddingWeight».«conjVec_mem_blockNonzero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_conjVec_mem_blockNonzero_a81e138086ce
