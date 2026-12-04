-- Prove2me | Theorems.hex_49.hex_0b.Thm_GroundTheory_Automorphic_GJGlobal_measure_fundamentalDomain_rationalGLOne_lt_top
-- name    : GroundTheory.Automorphic.GJGlobal.measure_fundamentalDomain_rationalGLOne_lt_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:27:59.447163+00:00
-- url     : https://prove2.me/theorems/490b3f3b-cf11-5ebc-b9cb-5ec74a95b9bb
-- title:
--   GJGlobal: measure fundamental Domain rational GLOne lt top
-- statement:
--   The GJGlobal construction uses the measure fundamental Domain rational GLOne lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalMellin.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalMellin.lean#L62-L65

import Mathlib
import Definitions.hex_6f.hex_23.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalHaar
import Definitions.hex_e3.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalMellin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set ComplexConjugate
open scoped NumberField.AdeleRing ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction RightCosetSpace GroundTheory.Global
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.GJGlobal.measure_fundamentalDomain_rationalGLOne_lt_top :
    μ (fundamentalDomain (rationalGLOne K n)) < ⊤ := by sorry
