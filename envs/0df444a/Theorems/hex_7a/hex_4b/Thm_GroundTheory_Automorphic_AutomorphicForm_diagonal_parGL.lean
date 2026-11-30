-- Prove2me | Theorems.hex_7a.hex_4b.Thm_GroundTheory_Automorphic_AutomorphicForm_diagonal_parGL
-- name    : GroundTheory.Automorphic.AutomorphicForm.diagonal_parGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:03.732941+00:00
-- url     : https://prove2.me/theorems/7a4b8d40-382b-5a6e-9cb6-6f41f3dbe080
-- title:
--   Automorphic Form: diagonal par GL
-- statement:
--   The Automorphic Form construction uses the diagonal par GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L63-L68

import Mathlib
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {S : Finset ℕ}

theorem GroundTheory.Automorphic.AutomorphicForm.diagonal_parGL (ξ : PPos n S → K) :
    AdelicGLn.diagonal K n (parGL ξ) = parGL (fun p => algebraMap K 𝔸[K] (ξ p)) := by sorry
