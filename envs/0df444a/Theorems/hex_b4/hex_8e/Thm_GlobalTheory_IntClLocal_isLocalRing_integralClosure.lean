-- Prove2me | Theorems.hex_b4.hex_8e.Thm_GlobalTheory_IntClLocal_isLocalRing_integralClosure
-- name    : GlobalTheory.IntClLocal.isLocalRing_integralClosure
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:30:07.161158+00:00
-- url     : https://prove2.me/theorems/b48e8908-6427-5c49-a145-02440f21b525
-- title:
--   Int Cl Local: is Local Ring integral Closure
-- statement:
--   The Int Cl Local construction uses the is Local Ring integral Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsLocalRingOfIsIntegralOfHenselian.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsLocalRingOfIsIntegralOfHenselian.lean#L20-L23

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

theorem GlobalTheory.IntClLocal.isLocalRing_integralClosure : ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K], SH O → ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Algebra O Ω] [IsScalarTower O K Ω], IsLocalRing (integralClosure O Ω) := by sorry
