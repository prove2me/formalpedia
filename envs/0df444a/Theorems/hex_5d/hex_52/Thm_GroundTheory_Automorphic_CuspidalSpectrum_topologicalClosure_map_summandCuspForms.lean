-- Prove2me | Theorems.hex_5d.hex_52.Thm_GroundTheory_Automorphic_CuspidalSpectrum_topologicalClosure_map_summandCuspForms
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.topologicalClosure_map_summandCuspForms
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:31:07.26683+00:00
-- url     : https://prove2.me/theorems/5d52f9fa-e92e-5cc5-929b-01c014409eff
-- title:
--   Cuspidal Spectrum: topological Closure map summand Cusp Forms
-- statement:
--   The Cuspidal Spectrum construction uses the topological Closure map summand Cusp Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/Summand.lean#L348-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/Summand.lean#L348-L355

import Mathlib
import Definitions.hex_df.hex_d0.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Analytic
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
import Definitions.hex_b3.hex_74.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CuspSmooth
import Definitions.hex_7b.hex_99.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure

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
variable {V : Submodule ℂ (CuspL2 μ)} (hVc : IsClosed (V : Set (CuspL2 μ)))
  (hV : (cuspRepT μ).IsInvariant V)
include hVc hV

theorem GroundTheory.Automorphic.CuspidalSpectrum.topologicalClosure_map_summandCuspForms [CompleteSpace V]
    (hirr : ((cuspRepT μ).restrict V hV).IsIrreducible) (hne : summandCuspForms V ≠ ⊥) :
    ((summandCuspForms V).map (cuspVecL μ)).topologicalClosure = V := by sorry
