-- Prove2me | Theorems.hex_8a.hex_ca.Thm_GlobalTheory_norm_multiset_prod_near_one
-- name    : GlobalTheory.norm_multiset_prod_near_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:34:11.153481+00:00
-- url     : https://prove2.me/theorems/8aca26dc-5e0c-469c-aee0-4753beae1a48
-- title:
--   Global Theory: norm multiset prod near one
-- statement:
--   The Global Theory construction uses the norm multiset prod near one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNearOneMatrixNormBounds.lean#L7-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNearOneMatrixNormBounds.lean#L7-L27

import Mathlib
import Definitions.hex_30.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNearOneMatrixNormBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open GlobalTheory

theorem GlobalTheory.norm_multiset_prod_near_one (s : Multiset ℂ) (hs : ∀ μ ∈ s, ‖μ - 1‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) ^ Multiset.card s ≤ ‖s.prod‖ ∧ ‖s.prod‖ ≤ (3 / 2 : ℝ) ^ Multiset.card s := by sorry
