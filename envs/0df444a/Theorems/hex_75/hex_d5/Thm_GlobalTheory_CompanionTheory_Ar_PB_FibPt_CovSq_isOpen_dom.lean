-- Prove2me | Theorems.hex_75.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_CovSq_isOpen_dom
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FibPt.CovSq.isOpen_dom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:09:44.331658+00:00
-- url     : https://prove2.me/theorems/75d54cda-7e44-4ba3-bd0e-dc77cfa9c0cc
-- title:
--   Cov Sq: is Open dom
-- statement:
--   The Cov Sq construction uses the is Open dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MobiusChangeOfVariablesPair.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MobiusChangeOfVariablesPair.lean#L19-L23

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

theorem GlobalTheory.CompanionTheory.Ar.PB.FibPt.CovSq.isOpen_dom : IsOpen (dom g) := by sorry
