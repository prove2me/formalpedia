-- Prove2me | Theorems.hex_6b.hex_e5.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archimedeanProjection_mul_positiveScalar
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.archimedeanProjection_mul_positiveScalar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:49:49.279246+00:00
-- url     : https://prove2.me/theorems/6be55b7b-e28f-5e82-9f10-c94f2899225e
-- title:
--   Cuspidal Spectrum: archimedean Projection mul positive Scalar
-- statement:
--   The Cuspidal Spectrum construction uses the archimedean Projection mul positive Scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L152-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L152-L159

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.archimedeanProjection_mul_positiveScalar (hn : 0 < n) (a : archGroup K n) (s : {r : ℝ // 0 < r}) :
    archP K n (a * zInf K n s) = archP K n a := by sorry
