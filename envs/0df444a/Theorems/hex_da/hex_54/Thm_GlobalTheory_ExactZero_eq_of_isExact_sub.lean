-- Prove2me | Theorems.hex_da.hex_54.Thm_GlobalTheory_ExactZero_eq_of_isExact_sub
-- name    : GlobalTheory.ExactZero.eq_of_isExact_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:19:01.453116+00:00
-- url     : https://prove2.me/theorems/da549c5d-5ccc-5a9e-a271-d0f73a4479d5
-- title:
--   Exact Zero: eq of is Exact sub
-- statement:
--   The Exact Zero construction uses the eq of is Exact sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfExactTypeZero.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfExactTypeZero.lean#L31-L41

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_82.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfExactTypeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.CxForm
open GlobalTheory GlobalTheory.ExactZero

theorem GlobalTheory.ExactZero.eq_of_isExact_sub : ∀ (M : Type) [TopologicalSpace M] (n : ℕ) (A : HolAtlas M n) (α β : A.Fld),
    (∀ x, IsType 0 0 (α x)) → (∀ x, IsType 0 0 (β x)) → A.IsExact (α - β) → α = β := by sorry
