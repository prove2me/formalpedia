-- Prove2me | Theorems.hex_b2.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_section_latVec_d4dfccf0e577
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_section_latVec_d4dfccf0e577
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:56:13.547485+00:00
-- url     : https://prove2.me/theorems/b29e6041-b07e-5c29-aa1a-410fbb7a7cfa
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends section lat Vec d4dfccf0e577: P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends section lat Vec d4dfccf0e577
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends section lat Vec d4dfccf0e577 construction uses the P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends section lat Vec d4dfccf0e577 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L60-L65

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_section_latVec_d4dfccf0e577 {n : ℕ} {f : P.Fn} (hf : f ∈ thetaSec P.pt P.ch n) (u v : Fin P.g → ℤ)
    (w : Fin P.g → ℂ) : f (w + P.latVec u v) = P.autL n u v w * f w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«TorsAvgDescends».«section_latVec» := P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_section_latVec_d4dfccf0e577
