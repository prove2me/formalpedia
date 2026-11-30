-- Prove2me | Theorems.hex_d1.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_natMul_mem_of_map_rat_mem_594f9e95a6bc
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_natMul_mem_of_map_rat_mem_594f9e95a6bc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:40:23.496232+00:00
-- url     : https://prove2.me/theorems/d1f45f23-f0c8-5957-a94d-3ec2fb1a9b4b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel exists nat Mul mem of map rat mem 594f9e95a6bc: P2 M Ground Theory Heights  Heights Hilbert Samuel exists nat Mul mem of map rat mem 594f9e95a6bc
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel exists nat Mul mem of map rat mem 594f9e95a6bc construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel exists nat Mul mem of map rat mem 594f9e95a6bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeNullModP.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeNullModP.lean#L12-L28

import Mathlib
import Definitions.hex_ba.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullConeNullModP
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeNull
import Definitions.hex_22.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeNullModP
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_natMul_mem_of_map_rat_mem_594f9e95a6bc {σ : Type} (I : Ideal (MvPolynomial σ ℤ)) (f : MvPolynomial σ ℤ)
    (hf : map (Int.castRingHom ℚ) f ∈ Ideal.map (map (Int.castRingHom ℚ)) I) :
    ∃ M : ℕ, M ≠ 0 ∧ (M : MvPolynomial σ ℤ) * f ∈ I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«exists_natMul_mem_of_map_rat_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_natMul_mem_of_map_rat_mem_594f9e95a6bc
