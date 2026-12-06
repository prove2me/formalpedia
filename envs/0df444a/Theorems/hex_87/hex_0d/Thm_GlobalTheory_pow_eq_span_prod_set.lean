-- Prove2me | Theorems.hex_87.hex_0d.Thm_GlobalTheory_pow_eq_span_prod_set
-- name    : GlobalTheory.pow_eq_span_prod_set
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:50:31.307129+00:00
-- url     : https://prove2.me/theorems/870d1ed5-4769-53ac-8051-4142ac27817e
-- title:
--   Global Theory: pow eq span prod set
-- statement:
--   The Global Theory construction uses the pow eq span prod set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanScaledMappedRowDetsEqPowMulSpan.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanScaledMappedRowDetsEqPowMulSpan.lean#L19-L22

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_a3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Dets
import Definitions.hex_8c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanScaledMappedRowDetsEqPowMulSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Pointwise
open GlobalTheory

theorem GlobalTheory.pow_eq_span_prod_set {K : Type} [Field K] [NumberField K] (p : ℕ) (𝔟 : Submodule (𝓞 K) K) :
    𝔟 ^ p = Submodule.span (𝓞 K) (∏ _i ∈ (Finset.univ : Finset (Fin p)), (𝔟 : Set K)) := by sorry
