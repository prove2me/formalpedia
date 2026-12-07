-- Prove2me | Theorems.hex_78.hex_81.Thm_GlobalTheory_CompanionTheory_ThetaAvg_continuous_infPart
-- name    : GlobalTheory.CompanionTheory.ThetaAvg.continuous_infPart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:58:06.752498+00:00
-- url     : https://prove2.me/theorems/7881cb9d-19c5-5147-960e-fe00a3af3272
-- title:
--   Theta Avg: continuous inf Part
-- statement:
--   The Theta Avg construction uses the continuous inf Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/RationalUnitsHaarCharacterOne.lean#L139-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/RationalUnitsHaarCharacterOne.lean#L139-L141

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_09.hex_79.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherExtra
import Definitions.hex_96.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RationalUnitsHaarCharacterOne
import Theorems.hex_c6.hex_58.Thm_GroundTheory_Automorphic_Adele2_continuous_infPart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct Pointwise Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaAvg
variable (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ]
omit [Fintype κ]

theorem GlobalTheory.CompanionTheory.ThetaAvg.continuous_infPart : Continuous fun (x : κ → AdeleRing (𝓞 F) F) (i : κ) =>
    InfiniteAdeleRing.ringEquiv_mixedSpace F (x i).1 := by sorry
