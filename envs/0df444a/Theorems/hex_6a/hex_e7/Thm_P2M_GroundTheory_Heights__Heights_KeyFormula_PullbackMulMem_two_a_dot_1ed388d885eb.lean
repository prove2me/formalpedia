-- Prove2me | Theorems.hex_6a.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_two_a_dot_1ed388d885eb
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_two_a_dot_1ed388d885eb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:41:33.44964+00:00
-- url     : https://prove2.me/theorems/6ae7977a-115e-5992-9b3b-5563f9b6857a
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Pullback Mul Mem two a dot 1ed388d885eb: P2 M Ground Theory Heights  Heights Key Formula Pullback Mul Mem two a dot 1ed388d885eb
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Pullback Mul Mem two a dot 1ed388d885eb construction uses the P2 M Ground Theory Heights  Heights Key Formula Pullback Mul Mem two a dot 1ed388d885eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PPullbackMulMem.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PPullbackMulMem.lean#L13-L19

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_two_a_dot_1ed388d885eb {g : ℕ} (c : HalfChar g) (v : Fin g → ℤ) :
    ∃ s : ℤ, (c.a ⬝ᵥ intVec v) * 2 = s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«PullbackMulMem».«two_a_dot» := P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_two_a_dot_1ed388d885eb
