-- Prove2me | Theorems.hex_4a.hex_6b.Thm_GroundTheory_Automorphic_AutomorphicForm_continuous_quotTr
-- name    : GroundTheory.Automorphic.AutomorphicForm.continuous_quotTr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:13:47.339207+00:00
-- url     : https://prove2.me/theorems/4a6b2b4e-87a2-5f08-b442-ea78b8e3b83f
-- title:
--   Automorphic Form: continuous quot Tr
-- statement:
--   The Automorphic Form construction uses the continuous quot Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCusp.lean#L169-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCusp.lean#L169-L170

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
local notation "Γ₁" => Reduction.rationalGLOne K n

theorem GroundTheory.Automorphic.AutomorphicForm.continuous_quotTr (φ : cuspForms K n) (g : AdelicGLn.AdelicGL K n) : Continuous (quotTr φ g) := by sorry
