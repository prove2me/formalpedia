-- Prove2me | Theorems.hex_a9.hex_cf.Thm_GlobalTheory_NormEvalSubBound_norm_pow_sub_pow_le
-- name    : GlobalTheory.NormEvalSubBound.norm_pow_sub_pow_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:38:46.921648+00:00
-- url     : https://prove2.me/theorems/a9cfe180-cc7b-59ff-9661-6d0f9cc9b2af
-- title:
--   Norm Eval Sub Bound: norm pow sub pow le
-- statement:
--   The Norm Eval Sub Bound construction uses the norm pow sub pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormPowSubPowLe.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormPowSubPowLe.lean#L10-L25

import Mathlib
import Definitions.hex_6c.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPowSubPowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NormEvalSubBound
open Polynomial
variable {C : Type} [NormedField C] [IsUltrametricDist C]

theorem GlobalTheory.NormEvalSubBound.norm_pow_sub_pow_le {y a : C} (hy : ‖y‖ ≤ 1) (ha : ‖a‖ ≤ 1) (i : ℕ) :
    ‖y ^ i - a ^ i‖ ≤ ‖y - a‖ := by sorry
