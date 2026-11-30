-- Prove2me | Theorems.hex_ae.hex_aa.Thm_greenJ_contDiffAt
-- name    : greenJ_contDiffAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:08.969129+00:00
-- url     : https://prove2.me/theorems/aeaa8218-267e-5881-af5d-88d75aaf1456
-- title:
--   green J cont Diff At: green J cont Diff At
-- statement:
--   The green J cont Diff At construction uses the green J cont Diff At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7651-L7657
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7651-L7657

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem greenJ_contDiffAt {Ψ W : ℂ → ℝ} {z : ℂ} (hΨ : ContDiffAt ℝ 2 Ψ z)
    (hW : ContDiffAt ℝ 2 W z) (v : ℂ) : ContDiffAt ℝ 1 (greenJ Ψ W v) z := by sorry
