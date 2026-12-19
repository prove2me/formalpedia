-- Prove2me | Theorems.hex_c8.hex_dd.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_nonempty_adelicDecomposition_ofSummand
-- name    : GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.nonempty_adelicDecomposition_ofSummand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T00:33:02.867306+00:00
-- url     : https://prove2.me/theorems/c8ddac94-1a35-5101-b5bd-a7c3687b870b
-- title:
--   Cuspidal Automorphic Representation: nonempty adelic Decomposition of Summand
-- statement:
--   The Cuspidal Automorphic Representation construction uses the nonempty adelic Decomposition of Summand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/LocalComponents.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/LocalComponents.lean#L64-L68

import Mathlib
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_bb.hex_bc.Def_GroundTheory_AutomorphicForms_L2LocalComponents_LocalComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.AutomorphicForm
open CuspidalSpectrum Parabolic
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
variable (π : CuspidalAutomorphicRepresentation K n)
variable {μ : Measure (Reduction.normOneGL K n)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.nonempty_adelicDecomposition_ofSummand (V : Submodule ℂ (CuspL2 μ)) [CompleteSpace V]
    (hV : (cuspRepT μ).IsInvariant V) (hirr : ((cuspRepT μ).restrict V hV).IsIrreducible)
    (hne : summandCuspForms V ≠ ⊥) :
    Nonempty (AdelicDecomposition (ofSummand V hV hirr hne).toModule) := by sorry
