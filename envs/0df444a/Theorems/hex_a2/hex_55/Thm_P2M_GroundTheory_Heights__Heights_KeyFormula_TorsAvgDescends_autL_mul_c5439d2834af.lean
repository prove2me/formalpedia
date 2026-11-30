-- Prove2me | Theorems.hex_a2.hex_55.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_mul_c5439d2834af
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_mul_c5439d2834af
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:56:09.030333+00:00
-- url     : https://prove2.me/theorems/a2552d9c-8c50-5205-a098-cc07985e2141
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L mul c5439d2834af: P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L mul c5439d2834af
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L mul c5439d2834af construction uses the P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L mul c5439d2834af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L79-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L79-L98

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_0c.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PTorsAvgDescends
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
open GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
open RigSymForm
variable (P : RigSymForm ℂ)

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_mul_c5439d2834af (N m : ℕ) (k l : Fin P.g → ℤ) (y : Fin P.g → ℂ) :
    P.autL N ((m : ℤ) • k) ((m : ℤ) • l) ((m : ℂ) • y) = P.autL (N * m ^ 2) k l y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«TorsAvgDescends».«autL_mul» := P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_mul_c5439d2834af
