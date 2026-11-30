-- Prove2me | Theorems.hex_6d.hex_02.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_eval_conjVec_f121b5e88a1c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_eval_conjVec_f121b5e88a1c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:14:18.725359+00:00
-- url     : https://prove2.me/theorems/6d02cb85-7817-5a43-b4e3-ecb58e22a535
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight eval conj Vec f121b5e88a1c: P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight eval conj Vec f121b5e88a1c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight eval conj Vec f121b5e88a1c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight eval conj Vec f121b5e88a1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEmbeddingWeight.lean#L109-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEmbeddingWeight.lean#L109-L114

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_eval_conjVec_f121b5e88a1c (f : MRing ι) (z : (Σ k, ι k) → ℂ) :
    eval (conjVec z) (map (Int.castRingHom ℂ) f) = conj (eval z (map (Int.castRingHom ℂ) f)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«EmbeddingWeight».«eval_conjVec» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_eval_conjVec_f121b5e88a1c
