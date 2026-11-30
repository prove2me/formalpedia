-- Prove2me | Theorems.hex_bc.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_eq_zero_of_nsmul_eq_zero_of_norm_lt_46bdeb906ac5
-- name    : P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_eq_zero_of_nsmul_eq_zero_of_norm_lt_46bdeb906ac5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:41:32.443582+00:00
-- url     : https://prove2.me/theorems/bcb2f8b3-9bb2-5a69-a407-fa1649fef0f2
-- title:
--   P2 M Ground Theory Heights  Heights Torsion Equidistribution eq zero of nsmul eq zero of norm lt 46bdeb906ac5: P2 M Ground Theory Heights  Heights Torsion Equidistribution eq zero of nsmul eq zero of
-- statement:
--   The P2 M Ground Theory Heights  Heights Torsion Equidistribution eq zero of nsmul eq zero of norm lt 46bdeb906ac5 construction uses the P2 M Ground Theory Heights  Heights Torsion Equidistribution eq zero of nsmul eq zero of norm lt 46bdeb906ac5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FactorialBounds/PTorsionEquidistribution.lean#L16-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FactorialBounds/PTorsionEquidistribution.lean#L16-L39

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

theorem P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_eq_zero_of_nsmul_eq_zero_of_norm_lt_46bdeb906ac5 {m : ℕ} (hm : 0 < m) {y : AddCircle (1 : ℝ)}
    (hy : m • y = 0) (hn : ‖y‖ < 1 / m) : y = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TorsionEquidistribution».«eq_zero_of_nsmul_eq_zero_of_norm_lt» := P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_eq_zero_of_nsmul_eq_zero_of_norm_lt_46bdeb906ac5
