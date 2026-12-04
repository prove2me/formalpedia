-- Prove2me | Theorems.hex_9a.hex_14.Thm_GroundTheory_Automorphic_CuspidalSpectrum_mem_of_kernel_ne_zero
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.mem_of_kernel_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:50:10.382893+00:00
-- url     : https://prove2.me/theorems/9a146274-f470-5766-8e23-6f865e4428e3
-- title:
--   Cuspidal Spectrum: mem of kernel ne zero
-- statement:
--   The Cuspidal Spectrum construction uses the mem of kernel ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L232-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L232-L235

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.mem_of_kernel_ne_zero (hn : 0 < n) {κ : archGroup K n → ℂ} {a : archGroup K n}
    {s : {r : ℝ // 0 < r}} (h : κ (a * zInf K n s) ≠ 0) :
    s * detA K n a ∈ detA K n '' tsupport κ := by sorry
