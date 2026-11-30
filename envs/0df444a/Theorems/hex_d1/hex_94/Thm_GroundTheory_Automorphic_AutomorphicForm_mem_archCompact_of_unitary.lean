-- Prove2me | Theorems.hex_d1.hex_94.Thm_GroundTheory_Automorphic_AutomorphicForm_mem_archCompact_of_unitary
-- name    : GroundTheory.Automorphic.AutomorphicForm.mem_archCompact_of_unitary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:59:34.595423+00:00
-- url     : https://prove2.me/theorems/d1945457-a64c-55b1-9b45-1dd02c8ecdd5
-- title:
--   Automorphic Form: mem arch Compact of unitary
-- statement:
--   The Automorphic Form construction uses the mem arch Compact of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchPolar.lean#L18-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchPolar.lean#L18-L64

import Mathlib
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_6d.hex_51.Def_GroundTheory_AutomorphicForms_RealGroupsPolar
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction

theorem GroundTheory.Automorphic.AutomorphicForm.mem_archCompact_of_unitary (x : archGroup K n)
    (hr : ∀ v : {w : InfinitePlace K // IsReal w},
      realCompM v ((x : (ArchMatrix K n)ˣ) : ArchMatrix K n) ∈ unitaryGroup (Fin n) ℝ)
    (hc : ∀ v : {w : InfinitePlace K // IsComplex w},
      complexCompM v ((x : (ArchMatrix K n)ˣ) : ArchMatrix K n) ∈ unitaryGroup (Fin n) ℂ) :
    x ∈ archCompact K n := by sorry
