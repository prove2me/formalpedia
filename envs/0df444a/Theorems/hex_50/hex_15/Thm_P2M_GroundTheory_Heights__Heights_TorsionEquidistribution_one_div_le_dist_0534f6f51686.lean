-- Prove2me | Theorems.hex_50.hex_15.Thm_P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_one_div_le_dist_0534f6f51686
-- name    : P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_one_div_le_dist_0534f6f51686
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:41:35.080424+00:00
-- url     : https://prove2.me/theorems/5015b490-507f-5fc6-818e-f53a8984da89
-- title:
--   P2 M Ground Theory Heights  Heights Torsion Equidistribution one div le dist 0534f6f51686: P2 M Ground Theory Heights  Heights Torsion Equidistribution one div le dist 0534f6f51686
-- statement:
--   The P2 M Ground Theory Heights  Heights Torsion Equidistribution one div le dist 0534f6f51686 construction uses the P2 M Ground Theory Heights  Heights Torsion Equidistribution one div le dist 0534f6f51686 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FactorialBounds/PTorsionEquidistribution.lean#L41-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FactorialBounds/PTorsionEquidistribution.lean#L41-L57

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

theorem P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_one_div_le_dist_0534f6f51686 {n m : ℕ} (hm : 0 < m) {x y : Fin n → AddCircle (1 : ℝ)}
    (hx : x ∈ torusTorsion n m) (hy : y ∈ torusTorsion n m) (hxy : x ≠ y) :
    1 / (m : ℝ) ≤ dist x y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TorsionEquidistribution».«one_div_le_dist» := P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_one_div_le_dist_0534f6f51686
