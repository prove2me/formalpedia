-- Prove2me | Theorems.hex_cd.hex_df.Thm_GroundTheory_Automorphic_CuspidalSpectrum_F0fun_finOne_mul
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.F0fun_finOne_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:50:58.133925+00:00
-- url     : https://prove2.me/theorems/cddf194c-a507-5c5e-8a32-729bc12311aa
-- title:
--   Cuspidal Spectrum: F0fun fin One mul
-- statement:
--   The Cuspidal Spectrum construction uses the F0fun fin One mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L444-L458
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L444-L458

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
variable (U : Subgroup (AdelicGLn.integralFiniteGL K n))
  (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))

theorem GroundTheory.Automorphic.CuspidalSpectrum.F0fun_finOne_mul (κ : archGroup K n → ℂ) {u : AdelicGLn.integralFiniteGL K n} (hu : u ∈ U)
    (x : normOneGL K n) : F0fun U hU κ (finOne K n u * x) = F0fun U hU κ x := by sorry
