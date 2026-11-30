-- Prove2me | Theorems.hex_4b.hex_01.Thm_GlobalTheory_SplitOfNegPrime_isSplitAt
-- name    : GlobalTheory.SplitOfNegPrime.isSplitAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:08:23.50659+00:00
-- url     : https://prove2.me/theorems/4b01d9ae-149c-5e6a-a14f-de65f8a01ac0
-- title:
--   Split Of Neg Prime: is Split At
-- statement:
--   The Split Of Neg Prime construction uses the is Split At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsSplitPlaceBelowCMFieldOfSqrtNegPrime.lean#L21-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsSplitPlaceBelowCMFieldOfSqrtNegPrime.lean#L21-L44

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuationComplexConjOfNotSplit
import Definitions.hex_92.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSquareOneAddFourMul
import Definitions.hex_f4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSplitPlaceBelowCMFieldOfSqrtNegPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.SplitOfNegPrime

theorem GlobalTheory.SplitOfNegPrime.isSplitAt : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (p q : ℕ) (δ : L), 0 < p → δ ^ 2 = -(p : L) → ((8 * q : ℕ) : ℤ) ∣ (p : ℤ) + 1 → ∀ w : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal → GlobalTheory.UnitaryBC.IsSplitAt w := by sorry
