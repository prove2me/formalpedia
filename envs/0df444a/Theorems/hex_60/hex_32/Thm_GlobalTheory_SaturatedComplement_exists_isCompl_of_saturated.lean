-- Prove2me | Theorems.hex_60.hex_32.Thm_GlobalTheory_SaturatedComplement_exists_isCompl_of_saturated
-- name    : GlobalTheory.SaturatedComplement.exists_isCompl_of_saturated
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:08:16.940536+00:00
-- url     : https://prove2.me/theorems/6032066e-3d81-5340-9ec2-bdff1781bc42
-- title:
--   Saturated Complement: exists is Compl of saturated
-- statement:
--   The Saturated Complement construction uses the exists is Compl of saturated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsComplOfSaturated.lean#L5-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsComplOfSaturated.lean#L5-L35

import Mathlib
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsComplOfSaturated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SaturatedComplement

theorem GlobalTheory.SaturatedComplement.exists_isCompl_of_saturated {O M : Type} [CommRing O] [IsDomain O]
    [IsPrincipalIdealRing O] [AddCommGroup M] [Module O M] [Module.Finite O M]
    (N : Submodule O M) (h : ∀ (a : O) (x : M), a ≠ (0 : O) → a • x ∈ N → x ∈ N) :
    ∃ C : Submodule O M, IsCompl N C := by sorry
