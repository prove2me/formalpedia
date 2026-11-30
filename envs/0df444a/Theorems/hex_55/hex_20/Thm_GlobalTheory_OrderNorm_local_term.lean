-- Prove2me | Theorems.hex_55.hex_20.Thm_GlobalTheory_OrderNorm_local_term
-- name    : GlobalTheory.OrderNorm.local_term
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:07:18.716684+00:00
-- url     : https://prove2.me/theorems/55205a37-f8f3-5419-9c8d-fca3c19150b6
-- title:
--   Order Norm: local term
-- statement:
--   The Order Norm construction uses the local term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumLengthMulLogCardEqNegLogAdicAbvNorm.lean#L179-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumLengthMulLogCardEqNegLogAdicAbvNorm.lean#L179-L198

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

theorem GlobalTheory.OrderNorm.local_term {R : Type*} [CommRing R] (M : Submonoid R) (B : Type*) [CommRing B]
    [Algebra R B] [IsLocalization M B] (n : Ideal B) [n.IsPrime] (T : Type*) [CommRing T]
    [IsLocalRing T] [Algebra R T] [IsLocalization.AtPrime T (n.comap (algebraMap R B))] (t : R) :
    Module.length T (T ⧸ Ideal.span {algebraMap R T t}) =
      Module.length (Localization.AtPrime n) (Localization.AtPrime n ⧸
        Ideal.span {algebraMap B (Localization.AtPrime n) (algebraMap R B t)}) ∧
    Nat.card (ResidueField T) = Nat.card (ResidueField (Localization.AtPrime n)) := by sorry
