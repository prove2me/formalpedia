-- Prove2me | Theorems.hex_a9.hex_18.Thm_logHolo_eventuallyEq
-- name    : logHolo_eventuallyEq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:07:00.752135+00:00
-- url     : https://prove2.me/theorems/a9182519-d064-52c6-9a71-97d4ca337c08
-- title:
--   log Holo eventually Eq: log Holo eventually Eq
-- statement:
--   The log Holo eventually Eq construction uses the log Holo eventually Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5715-L5718
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5715-L5718

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {G : ℂ → ℝ} {a : ℂ → ℂ} {A r : ℝ} {c : ℂ}

theorem logHolo_eventuallyEq (hG : Integrable G) (ha : Measurable a) (hA : ∀ η, ‖a η‖ ≤ A)
    (hrA : r * A < 1) {w : ℂ} (hw : w ∈ ball c r) :
    logHolo G a c =ᶠ[𝓝 w] fun x => (logHoloC G a c x).re := by sorry
