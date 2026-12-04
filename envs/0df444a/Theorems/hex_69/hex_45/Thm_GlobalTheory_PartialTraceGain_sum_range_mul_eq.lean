-- Prove2me | Theorems.hex_69.hex_45.Thm_GlobalTheory_PartialTraceGain_sum_range_mul_eq
-- name    : GlobalTheory.PartialTraceGain.sum_range_mul_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:45:21.99857+00:00
-- url     : https://prove2.me/theorems/69452404-a3b9-5fb4-8fa7-00f39a53cba2
-- title:
--   Partial Trace Gain: sum range mul eq
-- statement:
--   The Partial Trace Gain construction uses the sum range mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormInertiaPartialTraceGeometricLe.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormInertiaPartialTraceGeometricLe.lean#L10-L17

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormInertiaPowPrimePowSubLeStatement
import Definitions.hex_5a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormGeomSumGaloisLeStatement
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormInertiaPartialTraceGeometricLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PartialTraceGain

theorem GlobalTheory.PartialTraceGain.sum_range_mul_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ) :
    ∑ i ∈ Finset.range (a * b), f i = ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, f (i + a * j) := by sorry
