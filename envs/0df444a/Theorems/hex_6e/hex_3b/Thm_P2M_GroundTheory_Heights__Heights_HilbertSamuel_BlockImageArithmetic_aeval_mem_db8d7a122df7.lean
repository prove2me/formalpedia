-- Prove2me | Theorems.hex_6e.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_aeval_mem_db8d7a122df7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_aeval_mem_db8d7a122df7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:16:31.92713+00:00
-- url     : https://prove2.me/theorems/6e3b37a4-9379-57cb-90ef-3e05cec5f2d7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Arithmetic aeval mem db8d7a122df7: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Arithmetic aeval mem db8d7a122df7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Arithmetic aeval mem db8d7a122df7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Arithmetic aeval mem db8d7a122df7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageArith.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageArith.lean#L54-L59

import Mathlib
import Definitions.hex_2d.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageArith
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_1b.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageArith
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageArithmetic
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_aeval_mem_db8d7a122df7 (F : IntermediateField ℚ Ω) (w : (Σ k, ι k) → Ω) (hw : ∀ p, w p ∈ F) (f : MRing ι) :
    aeval w f ∈ F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageArithmetic».«aeval_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_aeval_mem_db8d7a122df7
