-- Prove2me | Theorems.hex_ce.hex_69.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_nat_mul_mem_adjoin_int_2098503fe3c7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_nat_mul_mem_adjoin_int_2098503fe3c7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:17:44.654721+00:00
-- url     : https://prove2.me/theorems/ce698a02-8e13-51ca-ad2e-ae566667f901
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel exists nat mul mem adjoin int 2098503fe3c7: P2 M Ground Theory Heights  Heights Hilbert Samuel exists nat mul mem adjoin int 2098503fe3c7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel exists nat mul mem adjoin int 2098503fe3c7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel exists nat mul mem adjoin int 2098503fe3c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartDenominator.lean#L9-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartDenominator.lean#L9-L35

import Mathlib
import Definitions.hex_3e.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartDenominator
import Definitions.hex_92.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartDenominator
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_nat_mul_mem_adjoin_int_2098503fe3c7 {Ω : Type} [Field Ω] [CharZero Ω] (S : Set Ω) {x : Ω}
    (hx : x ∈ Algebra.adjoin ℚ S) : ∃ n : ℕ, 1 ≤ n ∧ (n : Ω) * x ∈ Algebra.adjoin ℤ S := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«exists_nat_mul_mem_adjoin_int» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_nat_mul_mem_adjoin_int_2098503fe3c7
