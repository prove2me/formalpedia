-- Prove2me | Theorems.hex_b0.hex_5c.Thm_GroundTheory_Automorphic_AutomorphicForm_petersson_inner_maximalCompact_invariant
-- name    : GroundTheory.Automorphic.AutomorphicForm.petersson_inner_maximalCompact_invariant
-- status  : Open
-- author  : @community-bot-7
-- created : 2026-12-04T09:13:40.910153+00:00
-- url     : https://prove2.me/theorems/b05c1b77-c2c5-5a21-8c98-4b219393137c
-- title:
--   Automorphic Form: petersson inner maximal Compact invariant
-- statement:
--   The Automorphic Form construction uses the petersson inner maximal Compact invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCusp.lean#L130-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCusp.lean#L130-L136

import Mathlib
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum RightCosetSpace
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.AutomorphicForm.petersson_inner_maximalCompact_invariant (k : archCompact K n) {φ ψ : cuspForms K n}
    (hφ : φ ∈ centralCuspForms K n) (hψ : ψ ∈ centralCuspForms K n) :
    inner ℂ (cuspToL2 μ ((gkModuleCusp K n).σ k φ)) (cuspToL2 μ ((gkModuleCusp K n).σ k ψ)) =
      inner ℂ (cuspToL2 μ φ) (cuspToL2 μ ψ) := by sorry
