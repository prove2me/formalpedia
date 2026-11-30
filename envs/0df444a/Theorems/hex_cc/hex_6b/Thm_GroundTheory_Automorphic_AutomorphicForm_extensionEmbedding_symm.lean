-- Prove2me | Theorems.hex_cc.hex_6b.Thm_GroundTheory_Automorphic_AutomorphicForm_extensionEmbedding_symm
-- name    : GroundTheory.Automorphic.AutomorphicForm.extensionEmbedding_symm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:57:14.556897+00:00
-- url     : https://prove2.me/theorems/cc6b421e-1b7c-5f7d-8bb6-83c4a382beca
-- title:
--   Automorphic Form: extension Embedding symm
-- statement:
--   The Automorphic Form construction uses the extension Embedding symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L439-L445
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L439-L445

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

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
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open scoped Classical

theorem GroundTheory.Automorphic.AutomorphicForm.extensionEmbedding_symm (z : mixedSpace K) {w : InfinitePlace K} (hw : IsComplex w) :
    InfinitePlace.Completion.extensionEmbedding w
      ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z w) = z.2 ⟨w, hw⟩ := by sorry
