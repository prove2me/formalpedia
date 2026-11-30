-- Prove2me | Theorems.hex_98.hex_69.Thm_laplacian_const_add
-- name    : laplacian_const_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:41:28.700116+00:00
-- url     : https://prove2.me/theorems/98699c10-97ff-5e56-a0f2-50505fddbba1
-- title:
--   laplacian const add: laplacian const add
-- statement:
--   The laplacian const add construction uses the laplacian const add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5967-L5973
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5967-L5973

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace

theorem laplacian_const_add {g : ℂ → ℝ} {w : ℂ} (c : ℝ) (hg : ContDiffAt ℝ 2 g w) :
    Laplacian.laplacian (fun x => c + g x) w = Laplacian.laplacian g w := by sorry
