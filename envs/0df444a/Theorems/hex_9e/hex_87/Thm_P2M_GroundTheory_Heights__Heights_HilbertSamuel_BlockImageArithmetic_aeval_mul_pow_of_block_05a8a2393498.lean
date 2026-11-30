-- Prove2me | Theorems.hex_9e.hex_87.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_aeval_mul_pow_of_block_05a8a2393498
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_aeval_mul_pow_of_block_05a8a2393498
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:16:31.951128+00:00
-- url     : https://prove2.me/theorems/9e87e359-2dfb-537f-b979-c8b3ae6ff2c6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Arithmetic aeval mul pow of block 05a8a2393498: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Arithmetic aeval mul pow o
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Arithmetic aeval mul pow of block 05a8a2393498 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Arithmetic aeval mul pow of block 05a8a2393498 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageArith.lean#L81-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageArith.lean#L81-L112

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
omit [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_aeval_mul_pow_of_block_05a8a2393498 (y w : (Σ k, ι k) → Ω) (k₀ : K) (z : Ω)
    (hw : ∀ i, w ⟨k₀, i⟩ * z = y ⟨k₀, i⟩) {f : MRing ι} {d : K → ℕ} (hf : IsMultiHomog f d)
    (hd : ∀ k, k ≠ k₀ → d k = 0) : aeval w f * z ^ d k₀ = aeval y f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageArithmetic».«aeval_mul_pow_of_block» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageArithmetic_aeval_mul_pow_of_block_05a8a2393498
