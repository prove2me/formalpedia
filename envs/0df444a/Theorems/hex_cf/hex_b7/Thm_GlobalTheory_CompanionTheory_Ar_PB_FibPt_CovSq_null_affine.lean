-- Prove2me | Theorems.hex_cf.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_CovSq_null_affine
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FibPt.CovSq.null_affine
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:33:54.961262+00:00
-- url     : https://prove2.me/theorems/cfb7aaf8-9dcd-4048-a1b5-efc631adaceb
-- title:
--   Cov Sq: null affine
-- statement:
--   The Cov Sq construction uses the null affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MobiusChangeOfVariablesPair.lean#L95-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MobiusChangeOfVariablesPair.lean#L95-L107

import Mathlib
import Definitions.hex_21.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContDiffAtFrameEntry
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_ac.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MobiusChangeOfVariablesPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FibPt GlobalTheory.CompanionTheory.Ar.PB.FibPt.CovSq
variable (g : Matrix (Fin 2) (Fin 2) ℂ)
variable {g}

theorem GlobalTheory.CompanionTheory.Ar.PB.FibPt.CovSq.null_affine {c d : ℂ} (h : c ≠ 0 ∨ d ≠ 0) : volume {a : ℂ | c + d * a = 0} = 0 := by sorry
