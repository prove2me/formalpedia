-- Prove2me | Theorems.hex_85.hex_d7.Thm_GlobalTheory_minpoly_eq_X_pow_sub_C_of_pow_mem
-- name    : GlobalTheory.minpoly_eq_X_pow_sub_C_of_pow_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:33:39.404431+00:00
-- url     : https://prove2.me/theorems/85d7fb66-f2d1-5e9c-942f-667bd748dd04
-- title:
--   Global Theory: minpoly eq X pow sub C of pow mem
-- statement:
--   The Global Theory construction uses the minpoly eq X pow sub C of pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsPthRootOfDerivationZero.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsPthRootOfDerivationZero.lean#L8-L24

import Mathlib
import Definitions.hex_2a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPthRootOfDerivationZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Polynomial IntermediateField
open GlobalTheory

theorem GlobalTheory.minpoly_eq_X_pow_sub_C_of_pow_mem {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (M : Subfield K) (hM : ∀ y : K, y ^ p ∈ M) (x : K) (hx : x ∉ M) :
    minpoly M x = X ^ p - C (⟨x ^ p, hM x⟩ : M) := by sorry
