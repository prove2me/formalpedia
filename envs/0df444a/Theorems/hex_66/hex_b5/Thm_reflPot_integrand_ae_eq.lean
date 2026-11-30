-- Prove2me | Theorems.hex_66.hex_b5.Thm_reflPot_integrand_ae_eq
-- name    : reflPot_integrand_ae_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:07:25.537038+00:00
-- url     : https://prove2.me/theorems/66b584c0-e68f-5a34-ba30-739fd032f99d
-- title:
--   refl Pot integrand ae eq: refl Pot integrand ae eq
-- statement:
--   The refl Pot integrand ae eq construction uses the refl Pot integrand ae eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6181-L6187
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6181-L6187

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

theorem reflPot_integrand_ae_eq {w : ℂ} (hw : w ≠ 0) :
    (fun η => Real.log ‖1 - conj η * w‖ * F η) =ᵐ[volume]
      fun η => Real.log ‖w‖ * F η + Real.log ‖(conj w)⁻¹ - η‖ * F η := by sorry
