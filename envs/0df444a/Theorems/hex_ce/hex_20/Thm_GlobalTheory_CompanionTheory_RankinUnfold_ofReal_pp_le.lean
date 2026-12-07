-- Prove2me | Theorems.hex_ce.hex_20.Thm_GlobalTheory_CompanionTheory_RankinUnfold_ofReal_pp_le
-- name    : GlobalTheory.CompanionTheory.RankinUnfold.ofReal_pp_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:21.013843+00:00
-- url     : https://prove2.me/theorems/ce20d86e-5ae3-56c8-81ef-9964b769962a
-- title:
--   Rankin Unfold: of Real pp le
-- statement:
--   The Rankin Unfold construction uses the of Real pp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingIntegralBottomRow.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingIntegralBottomRow.lean#L53-L55

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a3.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingIntegralBottomRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinUnfold
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RankinUnfold.ofReal_pp_le (k : Fin 4) (z : ℂ) : ENNReal.ofReal (pp k z) ≤ ‖z‖ₑ := by sorry
