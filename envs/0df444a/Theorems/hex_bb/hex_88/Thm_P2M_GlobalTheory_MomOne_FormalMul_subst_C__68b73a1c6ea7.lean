-- Prove2me | Theorems.hex_bb.hex_88.Thm_P2M_GlobalTheory_MomOne_FormalMul_subst_C__68b73a1c6ea7
-- name    : P2M_GlobalTheory_MomOne_FormalMul_subst_C__68b73a1c6ea7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:12:21.392194+00:00
-- url     : https://prove2.me/theorems/bb883085-fb1c-5de5-bb11-e9de5831b2d6
-- title:
--   P2 M Global Theory Mom One Formal Mul subst C  68b73a1c6ea7: P2 M Global Theory Mom One Formal Mul subst C  68b73a1c6ea7
-- statement:
--   The P2 M Global Theory Mom One Formal Mul subst C  68b73a1c6ea7 construction uses the P2 M Global Theory Mom One Formal Mul subst C  68b73a1c6ea7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormalGroupPadicMulIntegralVanishingOrder.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormalGroupPadicMulIntegralVanishingOrder.lean#L19-L19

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

theorem P2M_GlobalTheory_MomOne_FormalMul_subst_C__68b73a1c6ea7 (g : K⟦X⟧) (r : K) : ((C r : K⟦X⟧).subst g : K⟦X⟧) = C r := by sorry

alias «GlobalTheory».«MomOne».«FormalMul».«subst_C'» := P2M_GlobalTheory_MomOne_FormalMul_subst_C__68b73a1c6ea7
