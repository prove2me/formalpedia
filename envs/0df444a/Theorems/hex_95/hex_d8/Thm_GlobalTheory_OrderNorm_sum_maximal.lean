-- Prove2me | Theorems.hex_95.hex_d8.Thm_GlobalTheory_OrderNorm_sum_maximal
-- name    : GlobalTheory.OrderNorm.sum_maximal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:07:18.561149+00:00
-- url     : https://prove2.me/theorems/95d80e52-4ec3-5c92-bc99-4b09948bd3be
-- title:
--   Order Norm: sum maximal
-- statement:
--   The Order Norm construction uses the sum maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumLengthMulLogCardEqNegLogAdicAbvNorm.lean#L21-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumLengthMulLogCardEqNegLogAdicAbvNorm.lean#L21-L52

import Mathlib
import Definitions.hex_4b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsDiscreteValuationRingLocalizationOfIsDedekindD
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OrdFracEqValuationInvOfIsLocalization
import Definitions.hex_0e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumLengthMulLogCardEqNegLogAdicAbvNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing IsDiscreteValuationRing
open GlobalTheory
open GlobalTheory.OrderNorm

theorem GlobalTheory.OrderNorm.sum_maximal (A B : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [Algebra A B] [Module.Free A B] [Module.Finite A B]
    [Fintype (MaximalSpectrum B)] {x : B} (hx : x ∈ nonZeroDivisors B) :
    ∑ n : MaximalSpectrum B, ((Module.length (Localization.AtPrime n.asIdeal)
        (Localization.AtPrime n.asIdeal ⧸
          Ideal.span {algebraMap B (Localization.AtPrime n.asIdeal) x})).toNat : ℝ) *
        Real.log (Nat.card (ResidueField (Localization.AtPrime n.asIdeal))) =
      ((addVal A (Algebra.norm A x)).toNat : ℝ) * Real.log (Nat.card (ResidueField A)) := by sorry
