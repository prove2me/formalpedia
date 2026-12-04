-- Prove2me | Theorems.hex_bf.hex_03.Thm_GroundTheory_Automorphic_CuspidalSpectrum_zInf_mul_comm
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.zInf_mul_comm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:50:18.637878+00:00
-- url     : https://prove2.me/theorems/bf03beb4-1a3b-5050-aacf-5921c810b627
-- title:
--   Cuspidal Spectrum: z Inf mul comm
-- statement:
--   The Cuspidal Spectrum construction uses the z Inf mul comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L79-L81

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.zInf_mul_comm (s : {r : ℝ // 0 < r}) (a : archGroup K n) : zInf K n s * a = a * zInf K n s := by sorry
