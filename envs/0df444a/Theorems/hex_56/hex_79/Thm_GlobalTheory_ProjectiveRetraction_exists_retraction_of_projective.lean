-- Prove2me | Theorems.hex_56.hex_79.Thm_GlobalTheory_ProjectiveRetraction_exists_retraction_of_projective
-- name    : GlobalTheory.ProjectiveRetraction.exists_retraction_of_projective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:19:01.588921+00:00
-- url     : https://prove2.me/theorems/5679492a-d5a8-5f16-b649-041c99c7f368
-- title:
--   Projective Retraction: exists retraction of projective
-- statement:
--   The Projective Retraction construction uses the exists retraction of projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRetractionOfProjective.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRetractionOfProjective.lean#L8-L19

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_0d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRetractionOfProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ProjectiveRetraction
open NumberField

theorem GlobalTheory.ProjectiveRetraction.exists_retraction_of_projective {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) [Module.Projective R (M ⧸ N)] :
    ∃ p : M →ₗ[R] M, (∀ x, p x ∈ N) ∧ ∀ x ∈ N, p x = x := by sorry
