-- Prove2me | Theorems.hex_5f.hex_69.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_autL_ne_zero_2a02056a1474
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_autL_ne_zero_2a02056a1474
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:59:02.308136+00:00
-- url     : https://prove2.me/theorems/5f694bc6-de70-587c-a0e8-9539b054c82a
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form aut L ne zero 2a02056a1474: P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form aut L ne zero 2a02056a1474
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form aut L ne zero 2a02056a1474 construction uses the P2 M Ground Theory Heights  Heights Key Formula Rig Sym Form aut L ne zero 2a02056a1474 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/TorsionAverageBasics.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/TorsionAverageBasics.lean#L22-L23

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_86.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverageBasics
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
open Complex Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.KeyFormula.RigSymForm
variable {K : Type} [Field K] [Algebra K ℂ] (P : RigSymForm K)

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_autL_ne_zero_2a02056a1474 (N : ℕ) (u v : Fin P.g → ℤ) (w : Fin P.g → ℂ) : P.autL N u v w ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«RigSymForm».«autL_ne_zero» := P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_autL_ne_zero_2a02056a1474
