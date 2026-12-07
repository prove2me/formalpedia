-- Prove2me | Theorems.hex_a6.hex_ee.Thm_GlobalTheory_CompanionTheory_RsWhittaker_form_fourier
-- name    : GlobalTheory.CompanionTheory.RsWhittaker.form_fourier
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:34.339416+00:00
-- url     : https://prove2.me/theorems/a6ee01a0-c695-5260-ab52-bde1f124c659
-- title:
--   Rs Whittaker: form fourier
-- statement:
--   The Rs Whittaker construction uses the form fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftWhittakerExpansion.lean#L245-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftWhittakerExpansion.lean#L245-L271

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_43.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftWhittakerExpansion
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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RsWhittaker
open Ad3 Ad3.R
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ

theorem GlobalTheory.CompanionTheory.RsWhittaker.form_fourier {f : UpperHalfPlane → ℂ} {a : ℕ → ℂ}
    (hexp : ∀ τ : UpperHalfPlane, HasSum (fun n : ℕ => a n * Complex.exp (2 * Real.pi * Complex.I * n * τ)) (f τ))
    {y : ℝ} (hy : 0 < y) (σ : ℤ) (z : ℝ → UpperHalfPlane) (hz : ∀ x : ℝ, (z x : ℂ) = σ * x + y * Complex.I) :
    ∫ x in (0 : ℝ)..1, f (z x) * Complex.exp (2 * Real.pi * Complex.I * (x : ℝ)) =
      ∑' n : ℕ, if σ * n + 1 = 0 then a n * Complex.exp (-2 * Real.pi * n * y) else 0 := by sorry
