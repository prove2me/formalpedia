-- Prove2me | Theorems.hex_86.hex_bc.Thm_GroundTheory_Automorphic_CuspidalSpectrum_openSubgroupOf_subset
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.openSubgroupOf_subset
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:51:14.144862+00:00
-- url     : https://prove2.me/theorems/86bc720a-7b62-5f3a-82cf-599871becfc8
-- title:
--   Cuspidal Spectrum: open Subgroup Of subset
-- statement:
--   The Cuspidal Spectrum construction uses the open Subgroup Of subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L388-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L388-L392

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.openSubgroupOf_subset :
    (finOpenSubgroup U hU : Set (AdelicGLn.FiniteAdelicGL K n)) ⊆ AdelicGLn.integralFiniteGL K n := by sorry
