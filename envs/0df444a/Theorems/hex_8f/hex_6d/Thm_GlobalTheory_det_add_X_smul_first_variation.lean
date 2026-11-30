-- Prove2me | Theorems.hex_8f.hex_6d.Thm_GlobalTheory_det_add_X_smul_first_variation
-- name    : GlobalTheory.det_add_X_smul_first_variation
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:44:24.773943+00:00
-- url     : https://prove2.me/theorems/8f6d6c23-4631-47fc-b26a-c1e5ae6de37a
-- title:
--   Global Theory: det add X smul first variation
-- statement:
--   The Global Theory construction uses the det add X smul first variation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceAdjugateMulEqSumPermRing.lean#L29-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceAdjugateMulEqSumPermRing.lean#L29-L52

import Mathlib
import Definitions.hex_13.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceAdjugateMulEqSumPermRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Polynomial Matrix
open GlobalTheory

theorem GlobalTheory.det_add_X_smul_first_variation : ∀ (A : Type) [CommRing A] (n : Type) [Fintype n]
    [DecidableEq n] (M₀ N : Matrix n n A), ∃ p : Polynomial A,
    (M₀.map Polynomial.C + (Polynomial.X : Polynomial A) • N.map Polynomial.C).det =
      Polynomial.C M₀.det + Polynomial.X * Polynomial.C (M₀.adjugate * N).trace +
        Polynomial.X ^ 2 * p := by sorry
