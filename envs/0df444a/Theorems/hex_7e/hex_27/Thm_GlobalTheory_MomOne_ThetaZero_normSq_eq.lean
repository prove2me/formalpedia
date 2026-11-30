-- Prove2me | Theorems.hex_7e.hex_27.Thm_GlobalTheory_MomOne_ThetaZero_normSq_eq
-- name    : GlobalTheory.MomOne.ThetaZero.normSq_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:54:12.662381+00:00
-- url     : https://prove2.me/theorems/7e27d8d1-8634-5d07-b612-b43dc864c63c
-- title:
--   Theta Zero: norm Sq eq
-- statement:
--   The Theta Zero construction uses the norm Sq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsImagQuadOrderPairAndEvenTheta.lean#L90-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsImagQuadOrderPairAndEvenTheta.lean#L90-L95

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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ThetaZero

theorem GlobalTheory.MomOne.ThetaZero.normSq_eq {d : ℕ} (c : ℤ) (hc : (d : ℤ) + 1 = 8 * c) (u v : ℤ) :
    Complex.normSq ((u : ℂ) + (v : ℂ) * wK d) = ((u ^ 2 + u * v + 2 * c * v ^ 2 : ℤ) : ℝ) := by sorry
