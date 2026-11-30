-- Prove2me | Theorems.hex_74.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_two_dot_b_3db2e14d8a93
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_two_dot_b_3db2e14d8a93
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:41:34.547764+00:00
-- url     : https://prove2.me/theorems/741db54d-80c9-5d36-96aa-d8b617caea61
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Pullback Mul Mem two dot b 3db2e14d8a93: P2 M Ground Theory Heights  Heights Key Formula Pullback Mul Mem two dot b 3db2e14d8a93
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Pullback Mul Mem two dot b 3db2e14d8a93 construction uses the P2 M Ground Theory Heights  Heights Key Formula Pullback Mul Mem two dot b 3db2e14d8a93 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PPullbackMulMem.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PPullbackMulMem.lean#L21-L27

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_ed.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PPullbackMulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix Real
noncomputable section
open GroundTheory.Heights₂.Heights.KeyFormula.PullbackMulMem

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_two_dot_b_3db2e14d8a93 {g : ℕ} (c : HalfChar g) (u : Fin g → ℤ) :
    ∃ s : ℤ, (intVec u ⬝ᵥ c.b) * 2 = s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«PullbackMulMem».«two_dot_b» := P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_two_dot_b_3db2e14d8a93
