-- Prove2me | Theorems.hex_b9.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_term_periodic_023d71d5f5af
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_term_periodic_023d71d5f5af
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:56:10.042241+00:00
-- url     : https://prove2.me/theorems/b9e94836-53d5-5c23-8001-07164e18320e
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends term periodic 023d71d5f5af: P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends term periodic 023d71d5f5af
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends term periodic 023d71d5f5af construction uses the P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends term periodic 023d71d5f5af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L114-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L114-L125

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_term_periodic_023d71d5f5af {N m : ℕ} (hm : (m : ℂ) ≠ 0) {F : P.Fn}
    (hF : F ∈ thetaSec P.pt P.ch (N * m ^ 2)) (u v k l : Fin P.g → ℤ) (z : Fin P.g → ℂ) :
    term P N m F (u + (m : ℤ) • k) (v + (m : ℤ) • l) z = term P N m F u v z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«TorsAvgDescends».«term_periodic» := P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_term_periodic_023d71d5f5af
