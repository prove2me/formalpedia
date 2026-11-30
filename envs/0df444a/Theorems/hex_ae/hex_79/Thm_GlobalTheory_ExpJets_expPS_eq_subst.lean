-- Prove2me | Theorems.hex_ae.hex_79.Thm_GlobalTheory_ExpJets_expPS_eq_subst
-- name    : GlobalTheory.ExpJets.expPS_eq_subst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:10:50.726701+00:00
-- url     : https://prove2.me/theorems/ae794042-8150-58b5-bbd1-535d4b13144f
-- title:
--   Exp Jets: exp PS eq subst
-- statement:
--   The Exp Jets construction uses the exp PS eq subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormJetExpNegMulLe.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormJetExpNegMulLe.lean#L13-L27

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

theorem GlobalTheory.ExpJets.expPS_eq_subst (F : PowerSeries ℂ_[p]) (hF : constantCoeff F = 0) :
    expPS F = (PowerSeries.exp ℂ_[p]).subst F := by sorry
