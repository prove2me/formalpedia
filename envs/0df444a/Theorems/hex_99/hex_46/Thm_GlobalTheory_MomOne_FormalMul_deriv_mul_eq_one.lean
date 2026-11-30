-- Prove2me | Theorems.hex_99.hex_46.Thm_GlobalTheory_MomOne_FormalMul_deriv_mul_eq_one
-- name    : GlobalTheory.MomOne.FormalMul.deriv_mul_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:04:53.538964+00:00
-- url     : https://prove2.me/theorems/9946a9d3-b6c0-4962-83aa-25e3c178ea5b
-- title:
--   Formal Mul: deriv mul eq one
-- statement:
--   The Formal Mul construction uses the deriv mul eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormalGroupPadicMulIntegralVanishingOrder.lean#L85-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormalGroupPadicMulIntegralVanishingOrder.lean#L85-L87

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_d3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupNatMulSeriesProperties
import Definitions.hex_3e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupPadicMulIntegralVanishingOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.FormalMul
variable {K : Type*} [CommRing K]

theorem GlobalTheory.MomOne.FormalMul.deriv_mul_eq_one {U ℓ : K⟦X⟧} (hℓ : constantCoeff ℓ = 0) (h : U.subst ℓ = (X : K⟦X⟧)) :
    ((d⁄dX K U).subst ℓ : K⟦X⟧) * d⁄dX K ℓ = 1 := by sorry
