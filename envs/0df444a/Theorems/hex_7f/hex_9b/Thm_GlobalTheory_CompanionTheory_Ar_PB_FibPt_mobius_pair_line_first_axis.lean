-- Prove2me | Theorems.hex_7f.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_mobius_pair_line_first_axis
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FibPt.mobius_pair_line_first_axis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:10:32.381243+00:00
-- url     : https://prove2.me/theorems/7f9b65d7-bd5f-453e-8c91-f02908cbbf8c
-- title:
--   Fib Pt: mobius pair line first axis
-- statement:
--   The Fib Pt construction uses the mobius pair line first axis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MobiusPairAnalyticDetJacobianEq.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MobiusPairAnalyticDetJacobianEq.lean#L48-L54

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

theorem GlobalTheory.CompanionTheory.Ar.PB.FibPt.mobius_pair_line_first_axis {d : ℕ} (y : Fin d → ℂ) (a₀ a₁ t : ℂ) :
    (Fin.cons a₀ (Fin.cons a₁ y) : Fin (d + 2) → ℂ) + t • (Pi.single 0 1 : Fin (d + 2) → ℂ) =
      Fin.cons (a₀ + t) (Fin.cons a₁ y) := by sorry
