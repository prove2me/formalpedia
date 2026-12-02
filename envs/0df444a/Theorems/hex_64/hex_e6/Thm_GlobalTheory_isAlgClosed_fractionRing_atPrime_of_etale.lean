-- Prove2me | Theorems.hex_64.hex_e6.Thm_GlobalTheory_isAlgClosed_fractionRing_atPrime_of_etale
-- name    : GlobalTheory.isAlgClosed_fractionRing_atPrime_of_etale
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:24:43.117963+00:00
-- url     : https://prove2.me/theorems/64e62a8b-4902-5916-89c6-d59a48a6a472
-- title:
--   Global Theory: is Alg Closed fraction Ring at Prime of etale
-- statement:
--   The Global Theory construction uses the is Alg Closed fraction Ring at Prime of etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgClosedFractionRingAtPrimeOfEtale.lean#L9-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgClosedFractionRingAtPrimeOfEtale.lean#L9-L59

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgClosedFractionRingAtPrimeOfEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
open TensorProduct
open GlobalTheory

theorem GlobalTheory.isAlgClosed_fractionRing_atPrime_of_etale : ∀ (T E : Type) [CommRing T] [IsDomain T]
    [CommRing E] [Algebra T E] [Algebra.Etale T E] (P : Ideal E) [P.IsPrime]
    [IsDomain (Localization.AtPrime P)],
    IsAlgClosed (FractionRing T) → IsAlgClosed (FractionRing (Localization.AtPrime P)) := by sorry
