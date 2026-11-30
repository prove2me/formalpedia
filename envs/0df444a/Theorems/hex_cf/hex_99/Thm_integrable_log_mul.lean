-- Prove2me | Theorems.hex_cf.hex_99.Thm_integrable_log_mul
-- name    : integrable_log_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:17:13.67321+00:00
-- url     : https://prove2.me/theorems/cf9918ef-f9de-5362-8074-0ebb3644e366
-- title:
--   integrable log mul: integrable log mul
-- statement:
--   The integrable log mul construction uses the integrable log mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6176-L6179
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6176-L6179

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

theorem integrable_log_mul (hf : BddSupp F M ρ) (z : ℂ) :
    Integrable (fun η => Real.log ‖z - η‖ * F η) := by sorry
