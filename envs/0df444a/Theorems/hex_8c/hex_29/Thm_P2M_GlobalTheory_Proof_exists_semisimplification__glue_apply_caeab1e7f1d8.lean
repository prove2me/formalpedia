-- Prove2me | Theorems.hex_8c.hex_29.Thm_P2M_GlobalTheory_Proof_exists_semisimplification__glue_apply_caeab1e7f1d8
-- name    : P2M_GlobalTheory_Proof_exists_semisimplification__glue_apply_caeab1e7f1d8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:12:40.032349+00:00
-- url     : https://prove2.me/theorems/8c29ffcd-87ad-5127-ac9e-c4da7449f277
-- title:
--   P2 M Global Theory Proof exists semisimplification  glue apply caeab1e7f1d8: P2 M Global Theory Proof exists semisimplification  glue apply caeab1e7f1d8
-- statement:
--   The P2 M Global Theory Proof exists semisimplification  glue apply caeab1e7f1d8 construction uses the P2 M Global Theory Proof exists semisimplification  glue apply caeab1e7f1d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsSemisimplificationOf.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsSemisimplificationOf.lean#L26-L28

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

theorem P2M_GlobalTheory_Proof_exists_semisimplification__glue_apply_caeab1e7f1d8 (ρ s : Representation k Γ V) (U : Submodule k V) (p : V →ₗ[k] V) (hp : ∀ v, p v ∈ U)
    (hpU : ∀ u ∈ U, p u = u) (hρ : Stable ρ U) (hs : Stable s U) (g : Γ) (v : V) :
    glue ρ s U p hp hpU hρ hs g v = s g (p v) + (ρ g (v - p v) - p (ρ g (v - p v))) := by sorry

alias «GlobalTheory».«Proof».«exists_semisimplification'».«glue_apply» := P2M_GlobalTheory_Proof_exists_semisimplification__glue_apply_caeab1e7f1d8
