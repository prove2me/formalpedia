-- Prove2me | Theorems.hex_bf.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_quarter_le_norm_d979a6541e9f
-- name    : P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_quarter_le_norm_d979a6541e9f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:41:35.179187+00:00
-- url     : https://prove2.me/theorems/bfa83ee2-6a95-52a0-adad-05d738310b31
-- title:
--   P2 M Ground Theory Heights  Heights Torsion Equidistribution quarter le norm d979a6541e9f: P2 M Ground Theory Heights  Heights Torsion Equidistribution quarter le norm d979a6541e9f
-- statement:
--   The P2 M Ground Theory Heights  Heights Torsion Equidistribution quarter le norm d979a6541e9f construction uses the P2 M Ground Theory Heights  Heights Torsion Equidistribution quarter le norm d979a6541e9f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FactorialBounds/PTorsionEquidistribution.lean#L122-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FactorialBounds/PTorsionEquidistribution.lean#L122-L130

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
import Definitions.hex_e4.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PTorsionEquidistribution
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
open MeasureTheory Filter Metric Set Topology
noncomputable section
open GroundTheory.Heights₂.Heights.TorsionEquidistribution

theorem P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_quarter_le_norm_d979a6541e9f {t : ℝ} (h1 : 1 / 4 ≤ t) (h2 : t ≤ 3 / 4) :
    (1 / 4 : ℝ) ≤ ‖(t : AddCircle (1 : ℝ))‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TorsionEquidistribution».«quarter_le_norm» := P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_quarter_le_norm_d979a6541e9f
