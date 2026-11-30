-- Prove2me | Theorems.hex_c7.hex_13.Thm_GlobalTheory_MomOne_exists_pair_and_isTh
-- name    : GlobalTheory.MomOne.exists_pair_and_isTh
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:54:22.511126+00:00
-- url     : https://prove2.me/theorems/c713cb19-f35f-5433-bdf5-d91ce3b9c2ec
-- title:
--   Mom One: exists pair and is Th
-- statement:
--   The Mom One construction uses the exists pair and is Th property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsImagQuadOrderPairAndEvenTheta.lean#L169-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsImagQuadOrderPairAndEvenTheta.lean#L169-L175

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_19.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaTwoTorsionBasicProperties
import Definitions.hex_d6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImConjMulEqIntMulArea
import Definitions.hex_af.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsImagQuadOrderPairAndEvenTheta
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
noncomputable section
open GlobalTheory GlobalTheory.MomOne

theorem GlobalTheory.MomOne.exists_pair_and_isTh : ∀ d : ℕ, d.Prime → d % 16 = 7 → (∃ L : PeriodPair, IsOK d L ∧ L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = discr d) ∧ ∃ θ : ℂ → ℂ, IsTh d θ := by sorry
