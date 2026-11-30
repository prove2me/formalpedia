-- Prove2me | Theorems.hex_d4.hex_39.Thm_GlobalTheory_PowerScalarMembership_pow_smul_mem_of_le
-- name    : GlobalTheory.PowerScalarMembership.pow_smul_mem_of_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:19:45.184889+00:00
-- url     : https://prove2.me/theorems/d4398678-3eed-4417-8ca4-43d765c295f6
-- title:
--   Power Scalar Membership: pow smul mem of le
-- statement:
--   The Power Scalar Membership construction uses the pow smul mem of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowSmulMemOfLe.lean#L5-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowSmulMemOfLe.lean#L5-L10

import Mathlib
import Definitions.hex_62.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulMemOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PowerScalarMembership

theorem GlobalTheory.PowerScalarMembership.pow_smul_mem_of_le {O V : Type} [CommRing O] [AddCommGroup V] [Module O V]
    (L : Submodule O V) (c : O) {x : V} {m n : ℕ} (hmn : m ≤ n) (h : c ^ m • x ∈ L) :
    c ^ n • x ∈ L := by sorry
