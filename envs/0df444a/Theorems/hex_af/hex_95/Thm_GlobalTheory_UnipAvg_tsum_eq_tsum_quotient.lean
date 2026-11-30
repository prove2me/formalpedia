-- Prove2me | Theorems.hex_af.hex_95.Thm_GlobalTheory_UnipAvg_tsum_eq_tsum_quotient
-- name    : GlobalTheory.UnipAvg.tsum_eq_tsum_quotient
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:52:29.237295+00:00
-- url     : https://prove2.me/theorems/af9516fd-2b1c-48b1-87b2-76b21f0b3a80
-- title:
--   Unip Avg: tsum eq tsum quotient
-- statement:
--   The Unip Avg construction uses the tsum eq tsum quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsMulRightInvariantOfCovolumeOne.lean#L8-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsMulRightInvariantOfCovolumeOne.lean#L8-L26

import Mathlib
import Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMulRightInvariantOfCovolumeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
open GlobalTheory GlobalTheory.UnipAvg

theorem GlobalTheory.UnipAvg.tsum_eq_tsum_quotient {A : Type*} [Group A] (S : Subgroup A) (f : A → ℝ≥0∞) :
    ∑' a, f a = ∑' q : A ⧸ S, ∑' s : S, f (q.out * s) := by sorry
