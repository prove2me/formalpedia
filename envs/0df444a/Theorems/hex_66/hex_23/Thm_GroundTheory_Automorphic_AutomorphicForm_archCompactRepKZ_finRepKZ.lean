-- Prove2me | Theorems.hex_66.hex_23.Thm_GroundTheory_Automorphic_AutomorphicForm_archCompactRepKZ_finRepKZ
-- name    : GroundTheory.Automorphic.AutomorphicForm.archCompactRepKZ_finRepKZ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:45:00.794044+00:00
-- url     : https://prove2.me/theorems/6623e1f5-fa94-4134-a2f1-6f23f37d9636
-- title:
--   Automorphic Form: arch Compact Rep KZ fin Rep KZ
-- statement:
--   The Automorphic Form construction uses the arch Compact Rep KZ fin Rep KZ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStructure.lean#L138-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStructure.lean#L138-L144

import Mathlib
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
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
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction

theorem GroundTheory.Automorphic.AutomorphicForm.archCompactRepKZ_finRepKZ (k : archCompact K n) (h : AdelicGLn.FiniteAdelicGL K n)
    (φ : smoothKZ K n) :
    archCompactRepKZ K n k (finRepKZ K n h φ) = finRepKZ K n h (archCompactRepKZ K n k φ) := by sorry
