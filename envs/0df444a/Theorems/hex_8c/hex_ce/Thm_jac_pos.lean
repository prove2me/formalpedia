-- Prove2me | Theorems.hex_8c.hex_ce.Thm_jac_pos
-- name    : jac_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:12:18.012796+00:00
-- url     : https://prove2.me/theorems/8ccea4d0-5fa8-553e-93b5-a0088c571476
-- title:
--   jac pos: jac pos
-- statement:
--   The jac pos construction uses the jac pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1208-L1215
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1208-L1215

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem jac_pos (hG : DifferentiableOn ℂ G (ball 0 1)) (hinj : InjOn G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (θ : ℝ) : 0 < jac G r θ := by sorry
