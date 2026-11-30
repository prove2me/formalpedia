-- Prove2me | Theorems.hex_a9.hex_92.Thm_P2M_GroundTheory_Heights__Heights_sum_block_exponents_afe71c34c0c4
-- name    : P2M_GroundTheory_Heights__Heights_sum_block_exponents_afe71c34c0c4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:00:26.384812+00:00
-- url     : https://prove2.me/theorems/a99286df-cf98-4553-8825-a43a9e9256aa
-- title:
--   P2 M Ground Theory Heights  Heights sum block exponents afe71c34c0c4: P2 M Ground Theory Heights  Heights sum block exponents afe71c34c0c4
-- statement:
--   The P2 M Ground Theory Heights  Heights sum block exponents afe71c34c0c4 construction uses the P2 M Ground Theory Heights  Heights sum block exponents afe71c34c0c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/LowerBound.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/LowerBound.lean#L20-L32

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_3a.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_LowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable {K : Type*} [Field K] [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_sum_block_exponents_afe71c34c0c4 {m : Coord n →₀ ℕ} {δ : ι → ℕ}
    (h : Finsupp.weight (coordDeg n) m = δ) (k : ι) :
    ∑ i : Fin (n k + 1), m ⟨k, i⟩ = δ k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«sum_block_exponents» := P2M_GroundTheory_Heights__Heights_sum_block_exponents_afe71c34c0c4
