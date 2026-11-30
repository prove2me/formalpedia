-- Prove2me | Theorems.hex_b0.hex_67.Thm_GlobalTheory_KZ_ES_rootOfUnity_eq_one_of_val
-- name    : GlobalTheory.KZ.ES.rootOfUnity_eq_one_of_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:39:59.044277+00:00
-- url     : https://prove2.me/theorems/b067847f-5f3b-4de4-804f-58fbab577247
-- title:
--   ES: root Of Unity eq one of val
-- statement:
--   The ES construction uses the root Of Unity eq one of val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CyclotomicCharacterFrobV.lean#L9-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CyclotomicCharacterFrobV.lean#L9-L33

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_43.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CyclotomicCharacterFrobV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES

theorem GlobalTheory.KZ.ES.rootOfUnity_eq_one_of_val {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    {m : ℕ} (hm : ¬ v (m : K) < 1) {η : K} (hη : η ^ m = 1) (h1 : v (η - 1) < 1) : η = 1 := by sorry
