-- Prove2me | Theorems.hex_ba.hex_37.Thm_GroundTheory_Automorphic_Measures_parabolicChart_leftModulus
-- name    : GroundTheory.Automorphic.Measures.parabolicChart_leftModulus
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:39:41.052649+00:00
-- url     : https://prove2.me/theorems/ba375f9a-e624-595f-8951-28a8a2ffad80
-- title:
--   Measures: parabolic Chart left Modulus
-- statement:
--   The Measures construction uses the parabolic Chart left Modulus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MeasuresParabolic.lean#L153-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MeasuresParabolic.lean#L153-L158

import Mathlib
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_74.hex_4a.Def_GroundTheory_AutomorphicForms_MeasuresParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Measure Topology Filter Set ValuativeRel Iwasawa
open scoped NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.Measures
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : ℕ) {α : Type*} [LinearOrder α] (β : Fin n → α)
variable {F n β}

theorem GroundTheory.Automorphic.Measures.parabolicChart_leftModulus (p : blockUpper F n β) :
    (parabolicChart F n β).leftModulus p =
      distribHaarChar F (LinearEquiv.det (mulLeftLie F n β p)) := by sorry
