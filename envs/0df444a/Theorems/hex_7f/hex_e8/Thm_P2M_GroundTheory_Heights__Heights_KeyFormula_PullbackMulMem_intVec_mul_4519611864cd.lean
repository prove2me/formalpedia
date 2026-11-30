-- Prove2me | Theorems.hex_7f.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_intVec_mul_4519611864cd
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_intVec_mul_4519611864cd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:41:07.000165+00:00
-- url     : https://prove2.me/theorems/7fe85f1a-cdbc-5079-aeb0-6ef8f343d8f0
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Pullback Mul Mem int Vec mul 4519611864cd: P2 M Ground Theory Heights  Heights Key Formula Pullback Mul Mem int Vec mul 4519611864cd
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Pullback Mul Mem int Vec mul 4519611864cd construction uses the P2 M Ground Theory Heights  Heights Key Formula Pullback Mul Mem int Vec mul 4519611864cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PPullbackMulMem.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PPullbackMulMem.lean#L34-L36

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_intVec_mul_4519611864cd {g : ℕ} (m : ℕ) (u : Fin g → ℤ) :
    intVec (fun i => (m : ℤ) * u i) = (m : ℂ) • intVec u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«PullbackMulMem».«intVec_mul» := P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_intVec_mul_4519611864cd
