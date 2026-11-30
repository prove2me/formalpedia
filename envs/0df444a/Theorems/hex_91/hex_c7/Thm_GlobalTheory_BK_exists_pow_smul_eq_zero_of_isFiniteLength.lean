-- Prove2me | Theorems.hex_91.hex_c7.Thm_GlobalTheory_BK_exists_pow_smul_eq_zero_of_isFiniteLength
-- name    : GlobalTheory.BK.exists_pow_smul_eq_zero_of_isFiniteLength
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:56:21.917787+00:00
-- url     : https://prove2.me/theorems/91c7acde-54d2-4e88-a96f-bf8777d0ef5f
-- title:
--   BK: exists pow smul eq zero of is Finite Length
-- statement:
--   The BK construction uses the exists pow smul eq zero of is Finite Length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimePowSmulMemRangeOfFiniteLengthCoker.lean#L10-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimePowSmulMemRangeOfFiniteLengthCoker.lean#L10-L32

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowSmulMemRangeOfFiniteLengthCoker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries

theorem GlobalTheory.BK.exists_pow_smul_eq_zero_of_isFiniteLength {R : Type} [CommRing R] (r : R)
    (hr : ∀ b : R, IsUnit (1 - b * r)) (M : Type) [AddCommGroup M] [Module R M]
    (h : IsFiniteLength R M) : ∃ n : ℕ, ∀ m : M, r ^ n • m = 0 := by sorry
