-- Prove2me | Theorems.hex_a8.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_sum_log_finitePlace_add_sum_log_embedding_863363b0ac2a
-- name    : P2M_GroundTheory_Heights__Heights_sum_log_finitePlace_add_sum_log_embedding_863363b0ac2a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:37:14.075735+00:00
-- url     : https://prove2.me/theorems/a8bc817d-70b1-4222-8d23-a51770e6ceeb
-- title:
--   P2 M Ground Theory Heights  Heights sum log finite Place add sum log embedding 863363b0ac2a: P2 M Ground Theory Heights  Heights sum log finite Place add sum log embedding 863363b0ac2a
-- statement:
--   The P2 M Ground Theory Heights  Heights sum log finite Place add sum log embedding 863363b0ac2a construction uses the P2 M Ground Theory Heights  Heights sum log finite Place add sum log embedding 863363b0ac2a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/LowerBound.lean#L77-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/LowerBound.lean#L77-L100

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

theorem P2M_GroundTheory_Heights__Heights_sum_log_finitePlace_add_sum_log_embedding_863363b0ac2a {t : K} (ht : t ≠ 0) :
    (∑ᶠ v : FinitePlace K, Real.log (v t)) + ∑ σ : K →+* ℂ, Real.log ‖σ t‖ = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«sum_log_finitePlace_add_sum_log_embedding» := P2M_GroundTheory_Heights__Heights_sum_log_finitePlace_add_sum_log_embedding_863363b0ac2a
