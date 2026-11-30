-- Prove2me | Theorems.hex_92.hex_cc.Thm_GroundTheory_Automorphic_AutomorphicForm_finRep_archCompactRep_comm
-- name    : GroundTheory.Automorphic.AutomorphicForm.finRep_archCompactRep_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:40:00.894639+00:00
-- url     : https://prove2.me/theorems/92cc7691-21aa-5a44-b798-7820eebf8e4a
-- title:
--   Automorphic Form: fin Rep arch Compact Rep comm
-- statement:
--   The Automorphic Form construction uses the fin Rep arch Compact Rep comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Translation.lean#L316-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Translation.lean#L316-L322

import Mathlib
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_12.hex_f2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Translation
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
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
variable (K n)
variable {K n}

theorem GroundTheory.Automorphic.AutomorphicForm.finRep_archCompactRep_comm (h : AdelicGLn.FiniteAdelicGL K n) (k : archCompact K n)
    (φ : automorphicForms K n) :
    finRep K n h (archCompactRep K n k φ) = archCompactRep K n k (finRep K n h φ) := by sorry
