-- Prove2me | Theorems.hex_7d.hex_9f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_inner_def
-- name    : GroundTheory.Automorphic.Sobolev.SobolevSpace.inner_def
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T23:33:45.904323+00:00
-- url     : https://prove2.me/theorems/7d9f691f-473a-4c38-885d-634142862655
-- title:
--   Sobolev Space: inner def
-- statement:
--   The Sobolev Space construction uses the inner def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/Sobolev.lean#L102-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/Sobolev.lean#L102-L103

import Mathlib
import Definitions.hex_16.hex_48.Def_GroundTheory_AutomorphicForms_PartialDifferential_Sobolev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
open GroundTheory.Automorphic.Sobolev.SobolevSpace
variable {s : ℝ}

theorem GroundTheory.Automorphic.Sobolev.SobolevSpace.inner_def (u v : SobolevSpace E F s) :
    inner ℂ u v = inner ℂ (bessel s u) (bessel s v) := by sorry
