-- Prove2me | Theorems.hex_cc.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_preimage_expPos_posRealUnitInterval
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.preimage_expPos_posRealUnitInterval
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:51:16.98857+00:00
-- url     : https://prove2.me/theorems/cc3ca6ce-1874-551d-9a59-db4b315eb855
-- title:
--   Cuspidal Spectrum: preimage exp Pos pos Real Unit Interval
-- statement:
--   The Cuspidal Spectrum construction uses the preimage exp Pos pos Real Unit Interval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L175-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L175-L178

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.preimage_expPos_posRealUnitInterval : expPos ⁻¹' posRealUnitInterval = Icc (0 : ℝ) 1 := by sorry
