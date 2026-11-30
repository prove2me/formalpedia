-- Prove2me | Theorems.hex_9a.hex_64.Thm_integrable_reflPot_integrand
-- name    : integrable_reflPot_integrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:41:48.166214+00:00
-- url     : https://prove2.me/theorems/9a64d378-2f32-5b32-a551-b1674404afbb
-- title:
--   integrable refl Pot integrand: integrable refl Pot integrand
-- statement:
--   The integrable refl Pot integrand construction uses the integrable refl Pot integrand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6189-L6194
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6189-L6194

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
variable {F : ℂ → ℝ} {M ρ : ℝ}

theorem integrable_reflPot_integrand (hf : BddSupp F M ρ) (w : ℂ) :
    Integrable (fun η => Real.log ‖1 - conj η * w‖ * F η) := by sorry
