-- Prove2me | Theorems.hex_d8.hex_ed.Thm_GlobalTheory_MomOne_TorsionReduction_third_big
-- name    : GlobalTheory.MomOne.TorsionReduction.third_big
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:06:46.704626+00:00
-- url     : https://prove2.me/theorems/d8ed0dc8-c6af-51e9-b177-f196f3bad569
-- title:
--   Torsion Reduction: third big
-- statement:
--   The Torsion Reduction construction uses the third big property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MulPowTwoLeTripleProdOfGe.lean#L106-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MulPowTwoLeTripleProdOfGe.lean#L106-L159

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TorsionReduction
open IsUltrametricDist WeierstrassCurve GlobalTheory.TorsionIntegral
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.MomOne.TorsionReduction.third_big {a₁ a₂ a₃ a₄ a₆ x₁ x₂ x₃ l n : K} (h₁ : ‖a₁‖ ≤ 1) (h₂ : ‖a₂‖ ≤ 1)
    (h₃ : ‖a₃‖ ≤ 1) (h₄ : ‖a₄‖ ≤ 1) (h₆ : ‖a₆‖ ≤ 1)
    (e1 : x₁ + x₂ + x₃ = l ^ 2 + a₁ * l - a₂)
    (e2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = a₄ - 2 * l * n - a₁ * n - a₃ * l)
    (e3 : x₁ * x₂ * x₃ = n ^ 2 + a₃ * n - a₆) (h12 : ‖x₂‖ ≤ ‖x₁‖) (h2 : 1 < ‖x₂‖) :
    ‖x₂‖ ≤ ‖x₃‖ := by sorry
