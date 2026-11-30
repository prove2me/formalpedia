-- Prove2me | Theorems.hex_d8.hex_20.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_torsAvg_eq_1c5fb0d23881
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_torsAvg_eq_1c5fb0d23881
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:56:14.0624+00:00
-- url     : https://prove2.me/theorems/d8208509-1a7d-5d71-ba58-62cbcecc544f
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends tors Avg eq 1c5fb0d23881: P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends tors Avg eq 1c5fb0d23881
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends tors Avg eq 1c5fb0d23881 construction uses the P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends tors Avg eq 1c5fb0d23881 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L103-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L103-L105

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_torsAvg_eq_1c5fb0d23881 (N m : ℕ) (F : P.Fn) (z : Fin P.g → ℂ) :
    P.torsAvg N m F z = ((m : ℂ) ^ (2 * P.g))⁻¹ *
      ∑ u : Fin P.g → Fin m, ∑ v : Fin P.g → Fin m, term P N m F (torsIdx u) (torsIdx v) z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«TorsAvgDescends».«torsAvg_eq» := P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_torsAvg_eq_1c5fb0d23881
