-- Prove2me | Theorems.hex_b7.hex_53.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_conjVec_conjVec_eb490ac5eebe
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_conjVec_conjVec_eb490ac5eebe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:19:17.378795+00:00
-- url     : https://prove2.me/theorems/b75360bc-f1b3-5fff-be2d-c9bd6d01164b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight conj Vec conj Vec eb490ac5eebe: P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight conj Vec conj Vec eb490ac5eebe
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight conj Vec conj Vec eb490ac5eebe construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight conj Vec conj Vec eb490ac5eebe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEmbeddingWeight.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEmbeddingWeight.lean#L48-L50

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_conjVec_conjVec_eb490ac5eebe (z : (Σ k, ι k) → ℂ) : conjVec (conjVec z) = z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«EmbeddingWeight».«conjVec_conjVec» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_conjVec_conjVec_eb490ac5eebe
