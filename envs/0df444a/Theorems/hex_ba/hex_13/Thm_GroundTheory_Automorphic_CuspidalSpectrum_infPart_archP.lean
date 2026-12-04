-- Prove2me | Theorems.hex_ba.hex_13.Thm_GroundTheory_Automorphic_CuspidalSpectrum_infPart_archP
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.infPart_archP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:50:13.316074+00:00
-- url     : https://prove2.me/theorems/ba1382a5-974e-5e43-8095-13dff61c24f2
-- title:
--   Cuspidal Spectrum: inf Part arch P
-- statement:
--   The Cuspidal Spectrum construction uses the inf Part arch P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L144-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L144-L147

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.infPart_archP (a : archGroup K n) :
    infPart K n (archP K n a : AdelicGLn.AdelicGL K n) = a * (zInf K n (detA K n a))⁻¹ := by sorry
