-- Prove2me | Theorems.hex_81.hex_76.Thm_GroundTheory_Automorphic_AutomorphicForm_fg_span_AdU
-- name    : GroundTheory.Automorphic.AutomorphicForm.fg_span_AdU
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:30:07.45705+00:00
-- url     : https://prove2.me/theorems/81760ea9-3f60-5de0-b597-18ba3aed2578
-- title:
--   Automorphic Form: fg span Ad U
-- statement:
--   The Automorphic Form construction uses the fg span Ad U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/SmoothKZ.lean#L32-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/SmoothKZ.lean#L32-L67

import Mathlib
import Definitions.hex_12.hex_f2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Translation
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction

theorem GroundTheory.Automorphic.AutomorphicForm.fg_span_AdU (u : UEnv K n) :
    (Submodule.span ℝ (range fun a : archGroup K n => (isExpLieAlgebra K n).AdU a u)).FG := by sorry
