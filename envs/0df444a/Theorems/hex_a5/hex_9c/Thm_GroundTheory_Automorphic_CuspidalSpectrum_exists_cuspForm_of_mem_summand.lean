-- Prove2me | Theorems.hex_a5.hex_9c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_cuspForm_of_mem_summand
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.exists_cuspForm_of_mem_summand
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:22:22.06256+00:00
-- url     : https://prove2.me/theorems/a59c019c-63eb-5248-a406-66f2e9280821
-- title:
--   Cuspidal Spectrum: exists cusp Form of mem summand
-- statement:
--   The Cuspidal Spectrum construction uses the exists cusp Form of mem summand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsAreCuspForms.lean#L335-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsAreCuspForms.lean#L335-L342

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.exists_cuspForm_of_mem_summand (V : Submodule ℂ (CuspL2 μ)) [CompleteSpace V]
    (hV : (cuspRepT μ).IsInvariant V) (_hirr : ((cuspRepT μ).restrict V hV).IsIrreducible)
    {v : CuspL2 μ} (_hvV : v ∈ V) (hv : IsZKFinite μ v) :
    ∃ φ : cuspForms K n,
      ((cuspToL2 μ φ : cuspidalL2 μ) : Lp ℂ 2 (quotientMeasure Γ₁ μ)) = toLp μ v ∧
      ∀ (s : {r : ℝ // 0 < r}) (g : AdelicGLn.AdelicGL K n),
        (φ : AdelicGLn.AdelicGL K n → ℂ) (centralSection K n s * g) = (φ : AdelicGLn.AdelicGL K n → ℂ) g := by sorry
