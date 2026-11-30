-- Prove2me | Theorems.hex_70.hex_f0.Thm_GlobalTheory_SerTransport_taylorSeriesInParameter_rescale_of_algebraic
-- name    : GlobalTheory.SerTransport.taylorSeriesInParameter_rescale_of_algebraic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:51:27.594082+00:00
-- url     : https://prove2.me/theorems/70f01136-e271-581f-ac30-79f76843cbd0
-- title:
--   Ser Transport: taylor Series In Parameter rescale of algebraic
-- statement:
--   The Ser Transport construction uses the taylor Series In Parameter rescale of algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TaylorSeriesInParameterRescaleOfAlgebraic.lean#L96-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TaylorSeriesInParameterRescaleOfAlgebraic.lean#L96-L106

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorSeriesInParameterRescaleOfAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
open GlobalTheory GlobalTheory.SerTransport
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.SerTransport.taylorSeriesInParameter_rescale_of_algebraic (lam : Qbar →+* ℂ_[p]) {F : ℂ → ℂ} (hF : AlgEnt F) {β : ℂ} (hβ : β ∈ Qbar) :
    AlgEnt (fun z => F (β * z)) ∧
      GL3Theta.ser1 lam (fun z => F (β * z)) = rescale (lamC lam β) (GL3Theta.ser1 lam F) := by sorry
