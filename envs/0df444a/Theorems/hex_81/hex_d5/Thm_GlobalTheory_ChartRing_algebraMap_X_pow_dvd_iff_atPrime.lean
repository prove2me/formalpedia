-- Prove2me | Theorems.hex_81.hex_d5.Thm_GlobalTheory_ChartRing_algebraMap_X_pow_dvd_iff_atPrime
-- name    : GlobalTheory.ChartRing.algebraMap_X_pow_dvd_iff_atPrime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T13:14:27.64262+00:00
-- url     : https://prove2.me/theorems/81d5ab32-b8b8-4244-84e7-9f72599fface
-- title:
--   Chart Ring: algebra Map X pow dvd iff at Prime
-- statement:
--   The Chart Ring construction uses the algebra Map X pow dvd iff at Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/IrreducibleSpacePrimeSpectrumAway.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/IrreducibleSpacePrimeSpectrumAway.lean#L39-L41

import Mathlib
import Definitions.hex_72.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsAdicCompleteComapConstantCoeff
import Definitions.hex_0c.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IrreducibleSpacePrimeSpectrumAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.ChartRing
variable {O : Type*} [CommRing O] [IsDomain O]
variable (S : Type*) [CommRing S] [Algebra O⟦X⟧ S]
  [IsLocalization.AtPrime S (Ideal.span {X} : Ideal O⟦X⟧)]

theorem GlobalTheory.ChartRing.algebraMap_X_pow_dvd_iff_atPrime (a : ℕ) (f : O⟦X⟧) :
    algebraMap O⟦X⟧ S X ^ a ∣ algebraMap O⟦X⟧ S f ↔ X ^ a ∣ f := by sorry
