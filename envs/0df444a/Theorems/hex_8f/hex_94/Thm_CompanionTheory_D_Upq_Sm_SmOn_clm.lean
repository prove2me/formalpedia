-- Prove2me | Theorems.hex_8f.hex_94.Thm_CompanionTheory_D_Upq_Sm_SmOn_clm
-- name    : CompanionTheory.D.Upq.Sm.SmOn.clm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T12:24:37.360979+00:00
-- url     : https://prove2.me/theorems/8f94baae-d017-428d-ae89-42464859948b
-- title:
--   Sm On: clm
-- statement:
--   The Sm On construction uses the clm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/SmoothCyclicVectors/SmoothVec.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/SmoothCyclicVectors/SmoothVec.lean#L42-L46

import Mathlib
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_d5.hex_c1.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set
open scoped ContDiff
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.Sm
variable {E E' V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem CompanionTheory.D.Upq.Sm.SmOn.clm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {A : Set E} {f : E → V}
    (hf : SmOn A f) (L : V →L[ℝ] W) : SmOn A (fun a => L (f a)) := by sorry
