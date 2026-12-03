-- Prove2me | Theorems.hex_c0.hex_a4.Thm_GlobalTheory_IntClLocal_isLocalRing_of_isIntegral_of_henselian
-- name    : GlobalTheory.IntClLocal.isLocalRing_of_isIntegral_of_henselian
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:30:09.132725+00:00
-- url     : https://prove2.me/theorems/c0a4fbc9-4f36-55f3-be40-f653e838b29f
-- title:
--   Int Cl Local: is Local Ring of is Integral of henselian
-- statement:
--   The Int Cl Local construction uses the is Local Ring of is Integral of henselian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsLocalRingOfIsIntegralOfHenselian.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsLocalRingOfIsIntegralOfHenselian.lean#L9-L18

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsSepClosedResidueFieldPowerSeriesComplex
import Definitions.hex_9e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GaloisOfPrimePowerDegree
import Definitions.hex_88.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsLocalRingOfIsIntegralOfHenselian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing GlobalTheory.EtC TensorProduct
open GlobalTheory GlobalTheory.IntClLocal

theorem GlobalTheory.IntClLocal.isLocalRing_of_isIntegral_of_henselian (O : Type) [CommRing O] [HenselianLocalRing O]
    (S : Type) [CommRing S] [IsDomain S] [Algebra O S] [Algebra.IsIntegral O S] : IsLocalRing S := by sorry
