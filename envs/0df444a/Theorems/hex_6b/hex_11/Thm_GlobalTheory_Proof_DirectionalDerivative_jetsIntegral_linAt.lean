-- Prove2me | Theorems.hex_6b.hex_11.Thm_GlobalTheory_Proof_DirectionalDerivative_jetsIntegral_linAt
-- name    : GlobalTheory.Proof.DirectionalDerivative.jetsIntegral_linAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:10:47.403698+00:00
-- url     : https://prove2.me/theorems/6b1152ce-b13c-51b0-bce2-12ff295a9f41
-- title:
--   Directional Derivative: jets Integral lin At
-- statement:
--   The Directional Derivative construction uses the jets Integral lin At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DerivationCoordinateChange.lean#L77-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DerivationCoordinateChange.lean#L77-L96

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
variable {p : ℕ} [Fact p.Prime] {σ κ : Type}

theorem GlobalTheory.Proof.DirectionalDerivative.jetsIntegral_linAt [Fintype σ] [Fintype κ] (c : σ → κ → ℂ_[p]) (Good : MvPowerSeries σ ℂ_[p] → Prop)
    (h0 : ∀ G, Good G → ‖constantCoeff G‖ ≤ 1) (hc : ∀ x G, Good G → Good (dirDer (fun k => c k x) G))
    (G : MvPowerSeries σ ℂ_[p]) (hG : Good G) : JetsIntegral (linAt c G) := by sorry
