-- Prove2me | Theorems.hex_6f.hex_47.Thm_GlobalTheory_CompanionTheory_RSZeta_differentiable_integral_cpow_of_one_le
-- name    : GlobalTheory.CompanionTheory.RSZeta.differentiable_integral_cpow_of_one_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:26.608387+00:00
-- url     : https://prove2.me/theorems/6f47689b-fe61-5e57-b9c5-87fda7e09c66
-- title:
--   RSZeta: differentiable integral cpow of one le
-- statement:
--   The RSZeta construction uses the differentiable integral cpow of one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiablePartialZetaIntegral.lean#L10-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiablePartialZetaIntegral.lean#L10-L65

import Mathlib
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Definitions.hex_da.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiablePartialZetaIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSZeta

theorem GlobalTheory.CompanionTheory.RSZeta.differentiable_integral_cpow_of_one_le {X : Type*} [MeasurableSpace X] (ν : Measure X) (D : X → ℝ)
    (w : X → ℂ) (hD : Measurable D) (hw : Measurable w) (h1 : ∀ᵐ x ∂ν, 1 ≤ D x)
    (hfin : ∀ σ : ℝ, 1 < σ → ∫⁻ x, ‖w x‖ₑ * ENNReal.ofReal (D x ^ σ) ∂ν < ∞) :
    Differentiable ℂ (fun s : ℂ => ∫ x, w x * ((D x : ℝ) : ℂ) ^ s ∂ν) := by sorry
