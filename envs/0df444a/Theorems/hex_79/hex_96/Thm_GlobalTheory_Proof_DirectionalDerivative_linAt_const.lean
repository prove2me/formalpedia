-- Prove2me | Theorems.hex_79.hex_96.Thm_GlobalTheory_Proof_DirectionalDerivative_linAt_const
-- name    : GlobalTheory.Proof.DirectionalDerivative.linAt_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:10:47.398768+00:00
-- url     : https://prove2.me/theorems/7996ba4a-0c6e-507b-a582-1bb3fa7347f8
-- title:
--   Directional Derivative: lin At const
-- statement:
--   The Directional Derivative construction uses the lin At const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DerivationCoordinateChange.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DerivationCoordinateChange.lean#L52-L54

import Mathlib
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PolynomialIntegralityJets
import Definitions.hex_8a.hex_67.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTieAlg
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_fa.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DerivationCoordinateChange
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.Proof.DirectionalDerivative.linAt_const [Fintype κ] (c : σ → κ → ℂ_[p]) (k : σ) :
    constantCoeff (∑ x : κ, algebraMap ℂ_[p] (MvPowerSeries κ ℂ_[p]) (c k x) * X x) = 0 := by sorry
