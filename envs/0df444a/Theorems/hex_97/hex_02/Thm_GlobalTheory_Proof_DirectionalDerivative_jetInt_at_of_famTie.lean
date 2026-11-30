-- Prove2me | Theorems.hex_97.hex_02.Thm_GlobalTheory_Proof_DirectionalDerivative_jetInt_at_of_famTie
-- name    : GlobalTheory.Proof.DirectionalDerivative.jetInt_at_of_famTie
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:57:23.403836+00:00
-- url     : https://prove2.me/theorems/9702362a-2c53-5259-8646-dac0a4fa638c
-- title:
--   Directional Derivative: jet Int at of fam Tie
-- statement:
--   The Directional Derivative construction uses the jet Int at of fam Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DerivationCoordinateChange.lean#L339-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DerivationCoordinateChange.lean#L339-L344

import Mathlib
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PolynomialIntegralityJets
import Definitions.hex_8a.hex_67.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTieAlg
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_fa.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DerivationCoordinateChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPowerSeries
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.DirectionalDerivative
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.IndefiniteRowSideFullHecke.PolynomialIntegralityJets

theorem GlobalTheory.Proof.DirectionalDerivative.jetInt_at_of_famTie (D : D7) (Dx : DivX D) (Tw : TwForms D) (E : KerEnt D Dx Tw)
    (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Formalism.L2.Ker.Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ)
    (O : ∀ u μ, GL3Theta.LiftObj D (D.chTw u μ))
    (h : FamTie D cc δ χ → B.IntP χ ∧ GL3Theta.kerComb D cc δ (B.eNat χ)) :
    JetInt_at D Dx Tw E cc δ B χ O := by sorry
