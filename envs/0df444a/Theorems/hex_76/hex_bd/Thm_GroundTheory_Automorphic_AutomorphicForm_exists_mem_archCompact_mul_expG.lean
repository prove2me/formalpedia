-- Prove2me | Theorems.hex_76.hex_bd.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_mem_archCompact_mul_expG
-- name    : GroundTheory.Automorphic.AutomorphicForm.exists_mem_archCompact_mul_expG
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:59:38.085133+00:00
-- url     : https://prove2.me/theorems/76bd09f3-1394-5609-b666-5da7ec2f632a
-- title:
--   Automorphic Form: exists mem arch Compact mul exp G
-- statement:
--   The Automorphic Form construction uses the exists mem arch Compact mul exp G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchPolar.lean#L84-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchPolar.lean#L84-L142

import Mathlib
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_6d.hex_51.Def_GroundTheory_AutomorphicForms_RealGroupsPolar
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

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

theorem GroundTheory.Automorphic.AutomorphicForm.exists_mem_archCompact_mul_expG (a : archGroup K n) :
    ∃ k ∈ archCompact K n, ∃ Y : archLie K n, a = k * (isExpLieAlgebra K n).expG Y := by sorry
