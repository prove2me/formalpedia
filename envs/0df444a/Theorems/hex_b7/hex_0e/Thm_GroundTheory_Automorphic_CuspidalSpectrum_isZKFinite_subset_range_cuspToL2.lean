-- Prove2me | Theorems.hex_b7.hex_0e.Thm_GroundTheory_Automorphic_CuspidalSpectrum_isZKFinite_subset_range_cuspToL2
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.isZKFinite_subset_range_cuspToL2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:22:29.283614+00:00
-- url     : https://prove2.me/theorems/b70e0d9a-4191-5d2a-b96a-ac2a5a34cb78
-- title:
--   Cuspidal Spectrum: is ZKFinite subset range cusp To L2
-- statement:
--   The Cuspidal Spectrum construction uses the is ZKFinite subset range cusp To L2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsAreCuspForms.lean#L327-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsAreCuspForms.lean#L327-L333

import Mathlib
import Definitions.hex_13.hex_a6.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContinuous
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]

theorem GroundTheory.Automorphic.CuspidalSpectrum.isZKFinite_subset_range_cuspToL2 :
    {v : CuspL2 μ | IsZKFinite μ v} ⊆
      (toLp μ) ⁻¹' ((fun φ : cuspForms K n =>
        ((cuspToL2 μ φ : cuspidalL2 μ) : Lp ℂ 2 (quotientMeasure Γ₁ μ))) '' Set.univ) := by sorry
