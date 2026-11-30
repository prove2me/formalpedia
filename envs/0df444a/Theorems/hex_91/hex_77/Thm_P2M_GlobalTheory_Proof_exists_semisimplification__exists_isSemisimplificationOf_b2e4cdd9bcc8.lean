-- Prove2me | Theorems.hex_91.hex_77.Thm_P2M_GlobalTheory_Proof_exists_semisimplification__exists_isSemisimplificationOf_b2e4cdd9bcc8
-- name    : P2M_GlobalTheory_Proof_exists_semisimplification__exists_isSemisimplificationOf_b2e4cdd9bcc8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:21:09.292578+00:00
-- url     : https://prove2.me/theorems/9177d821-dd64-5564-af09-c12ab3147c14
-- title:
--   P2 M Global Theory Proof exists semisimplification  exists is Semisimplification Of b2e4cdd9bcc8: P2 M Global Theory Proof exists semisimplification  exists is Semisimplification Of b2e4cdd9bcc8
-- statement:
--   The P2 M Global Theory Proof exists semisimplification  exists is Semisimplification Of b2e4cdd9bcc8 construction uses the P2 M Global Theory Proof exists semisimplification  exists is Semisimplification Of b2e4cdd9bcc8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsSemisimplificationOf.lean#L281-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsSemisimplificationOf.lean#L281-L319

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

theorem P2M_GlobalTheory_Proof_exists_semisimplification__exists_isSemisimplificationOf_b2e4cdd9bcc8 : ∀ {k Γ : Type} [Field k] [Group Γ] {V : Type} [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (ρ : Representation k Γ V),
    ∃ s : Representation k Γ V, GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents.IsSemisimplificationOf s ρ := by sorry

alias «GlobalTheory».«Proof».«exists_semisimplification'».«exists_isSemisimplificationOf» := P2M_GlobalTheory_Proof_exists_semisimplification__exists_isSemisimplificationOf_b2e4cdd9bcc8
