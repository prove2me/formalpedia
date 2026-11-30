-- Prove2me | Theorems.hex_4e.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_Num_FibreComp_length_toNat_ne_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FibreComp.length_toNat_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:49:09.817317+00:00
-- url     : https://prove2.me/theorems/4e28d42b-f96f-57c1-80c1-ecc13dfbf280
-- title:
--   Fibre Comp: length to Nat ne zero
-- statement:
--   The Fibre Comp construction uses the length to Nat ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FibreComponentDivisorProperties.lean#L54-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FibreComponentDivisorProperties.lean#L54-L122

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_68.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FibreComponentDivisorProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FibreComp

theorem GlobalTheory.CompanionTheory.Ar.Num.FibreComp.length_toNat_ne_zero {S : Type} [CommRing S] [IsNoetherianRing S] {J W : Ideal S}
    [hWp : W.IsPrime] (hW : W ∈ J.minimalPrimes) :
    (Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl (S ⧸ J))).toNat ≠ 0 := by sorry
