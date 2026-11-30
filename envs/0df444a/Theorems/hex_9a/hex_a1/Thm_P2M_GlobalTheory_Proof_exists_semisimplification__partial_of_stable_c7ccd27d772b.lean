-- Prove2me | Theorems.hex_9a.hex_a1.Thm_P2M_GlobalTheory_Proof_exists_semisimplification__partial_of_stable_c7ccd27d772b
-- name    : P2M_GlobalTheory_Proof_exists_semisimplification__partial_of_stable_c7ccd27d772b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:24:19.841587+00:00
-- url     : https://prove2.me/theorems/9aa12195-b82b-5fcc-b7cd-4e3aafb6cedc
-- title:
--   P2 M Global Theory Proof exists semisimplification  partial of stable c7ccd27d772b: P2 M Global Theory Proof exists semisimplification  partial of stable c7ccd27d772b
-- statement:
--   The P2 M Global Theory Proof exists semisimplification  partial of stable c7ccd27d772b construction uses the P2 M Global Theory Proof exists semisimplification  partial of stable c7ccd27d772b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsSemisimplificationOf.lean#L276-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsSemisimplificationOf.lean#L276-L279

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_cf.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SemisimplificationConstituents
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.exists_semisimplification'
variable {k Γ : Type} [Field k] [Group Γ] {V : Type} [AddCommGroup V] [Module k V]

theorem P2M_GlobalTheory_Proof_exists_semisimplification__partial_of_stable_c7ccd27d772b [FiniteDimensional k V] (ρ : Representation k Γ V) (U : Submodule k V) :
    Stable ρ U → Partial ρ U := by sorry

alias «GlobalTheory».«Proof».«exists_semisimplification'».«partial_of_stable» := P2M_GlobalTheory_Proof_exists_semisimplification__partial_of_stable_c7ccd27d772b
