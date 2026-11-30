-- Prove2me | Theorems.hex_62.hex_bb.Thm_GlobalTheory_BK_Cycle_sum_sub_one
-- name    : GlobalTheory.BK.Cycle.sum_sub_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:53:29.696255+00:00
-- url     : https://prove2.me/theorems/62bb8299-ea10-51b8-9d0c-caca89de4ff2
-- title:
--   Cycle: sum sub one
-- statement:
--   The Cycle construction uses the sum sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L296-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L296-L296

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_6b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Cycle
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.BK.Cycle.sum_sub_one {a : ℕ} [NeZero a] (d : ZMod a → ℕ) : ∑ τ, d (τ - 1) = ∑ τ, d τ := by sorry
