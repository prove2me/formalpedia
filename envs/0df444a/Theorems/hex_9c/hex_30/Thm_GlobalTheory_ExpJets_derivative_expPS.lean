-- Prove2me | Theorems.hex_9c.hex_30.Thm_GlobalTheory_ExpJets_derivative_expPS
-- name    : GlobalTheory.ExpJets.derivative_expPS
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:34:22.723639+00:00
-- url     : https://prove2.me/theorems/9c30fea2-b399-5bfe-99a5-c4c86d01dc5e
-- title:
--   Exp Jets: derivative exp PS
-- statement:
--   The Exp Jets construction uses the derivative exp PS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormJetExpNegMulLe.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormJetExpNegMulLe.lean#L29-L32

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_2c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormJetExpNegMulLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ExpJets
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.ExpJets.derivative_expPS (F : PowerSeries ℂ_[p]) (hF : constantCoeff F = 0) :
    d⁄dX ℂ_[p] (expPS F) = expPS F * d⁄dX ℂ_[p] F := by sorry
