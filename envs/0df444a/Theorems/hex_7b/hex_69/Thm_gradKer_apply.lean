-- Prove2me | Theorems.hex_7b.hex_69.Thm_gradKer_apply
-- name    : gradKer_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:41:25.452311+00:00
-- url     : https://prove2.me/theorems/7b69663b-9624-49c9-8b58-0650857ee92e
-- title:
--   grad Ker apply: grad Ker apply
-- statement:
--   The grad Ker apply construction uses the grad Ker apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5909-L5910
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5909-L5910

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
variable {h : ℂ → ℝ}

theorem gradKer_apply (y u : ℂ) : gradKer y u = (‖y‖ ^ 2)⁻¹ * (y.re * u.re + y.im * u.im) := by sorry
