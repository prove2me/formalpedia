-- Prove2me | Theorems.hex_ba.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_hasDerivAt_mob_line
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FibPt.hasDerivAt_mob_line
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:10:32.328546+00:00
-- url     : https://prove2.me/theorems/ba008c52-0367-4560-bcbd-c0077ab32e85
-- title:
--   Fib Pt: has Deriv At mob line
-- statement:
--   The Fib Pt construction uses the has Deriv At mob line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MobiusPairAnalyticDetJacobianEq.lean#L16-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MobiusPairAnalyticDetJacobianEq.lean#L16-L34

import Mathlib
import Definitions.hex_21.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContDiffAtFrameEntry
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_9d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MobiusPairAnalyticDetJacobianEq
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FibPt

theorem GlobalTheory.CompanionTheory.Ar.PB.FibPt.hasDerivAt_mob_line (G : Matrix (Fin 2) (Fin 2) ℂ) (a : ℂ) (h : den G a ≠ 0) :
    HasDerivAt (fun t : ℂ => mob G (a + t)) (mobD G a) 0 := by sorry
