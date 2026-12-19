-- Prove2me | Theorems.hex_75.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_mem_summandCuspForms
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.mem_summandCuspForms
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:31:23.962179+00:00
-- url     : https://prove2.me/theorems/753c37c1-f50c-54da-8b8b-c6d66cfadac0
-- title:
--   Cuspidal Spectrum: mem summand Cusp Forms
-- statement:
--   The Cuspidal Spectrum construction uses the mem summand Cusp Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/Summand.lean#L235-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/Summand.lean#L235-L237

import Mathlib
import Definitions.hex_df.hex_d0.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Analytic
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
import Definitions.hex_b3.hex_74.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CuspSmooth
import Definitions.hex_7b.hex_99.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Polynomial
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction UnitaryAdmissible
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable {μ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.mem_summandCuspForms {V : Submodule ℂ (CuspL2 μ)} {φ : cuspForms K n} :
    φ ∈ summandCuspForms V ↔ φ ∈ centralCuspForms K n ∧ cuspVecL μ φ ∈ V := by sorry
