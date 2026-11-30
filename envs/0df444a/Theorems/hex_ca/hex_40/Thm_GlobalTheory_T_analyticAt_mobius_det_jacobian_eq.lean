-- Prove2me | Theorems.hex_ca.hex_40.Thm_GlobalTheory_T_analyticAt_mobius_det_jacobian_eq
-- name    : GlobalTheory.T.analyticAt_mobius_det_jacobian_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:14:45.961354+00:00
-- url     : https://prove2.me/theorems/ca40a20d-ce26-4d64-91f1-2f531f325c76
-- title:
--   T: analytic At mobius det jacobian eq
-- statement:
--   The T construction uses the analytic At mobius det jacobian eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AnalyticAtMobiusDetJacobianEqStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AnalyticAtMobiusDetJacobianEqStatement.lean#L8-L9

import Mathlib
import Definitions.hex_72.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticAtMobiusDetJacobianEq
import Definitions.hex_21.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContDiffAtFrameEntry
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_f9.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticAtMobiusDetJacobianEqStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.analyticAt_mobius_det_jacobian_eq : ∀ (d : ℕ) (g : (Fin d → ℂ) → Matrix (Fin 2) (Fin 2) ℂ), (∀ p q, Differentiable ℂ fun y' => g y' p q) → ∀ (y : Fin d → ℂ) (a : ℂ), GlobalTheory.CompanionTheory.Ar.PB.FibPt.den (g y) a ≠ 0 → AnalyticAt ℂ (GlobalTheory.CompanionTheory.Ar.PB.FibPt.mob1 g) (Fin.cons a y) ∧ (ReciprocityTheory.AnForm.A.jacC (GlobalTheory.CompanionTheory.Ar.PB.FibPt.mob1 g) (Fin.cons a y)).det = GlobalTheory.CompanionTheory.Ar.PB.FibPt.mobD (g y) a := by sorry
