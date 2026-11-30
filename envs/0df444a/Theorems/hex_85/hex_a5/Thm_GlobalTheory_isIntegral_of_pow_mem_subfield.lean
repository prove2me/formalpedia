-- Prove2me | Theorems.hex_85.hex_a5.Thm_GlobalTheory_isIntegral_of_pow_mem_subfield
-- name    : GlobalTheory.isIntegral_of_pow_mem_subfield
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:28:37.079245+00:00
-- url     : https://prove2.me/theorems/85a53dcf-40e9-440c-b85e-04c37cff7a02
-- title:
--   Global Theory: is Integral of pow mem subfield
-- statement:
--   The Global Theory construction uses the is Integral of pow mem subfield property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsPthRootOfDerivationZero.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsPthRootOfDerivationZero.lean#L26-L32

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

theorem GlobalTheory.isIntegral_of_pow_mem_subfield {K : Type} [Field K] (p : ℕ) [Fact p.Prime]
    (M : Subfield K) (hM : ∀ y : K, y ^ p ∈ M) (x : K) : IsIntegral M x := by sorry
