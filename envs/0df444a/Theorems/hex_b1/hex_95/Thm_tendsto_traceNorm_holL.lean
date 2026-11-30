-- Prove2me | Theorems.hex_b1.hex_95.Thm_tendsto_traceNorm_holL
-- name    : tendsto_traceNorm_holL
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:30.164516+00:00
-- url     : https://prove2.me/theorems/b195ea21-0ecd-522f-a7a7-f824ab434452
-- title:
--   tendsto trace Norm hol L: tendsto trace Norm hol L
-- statement:
--   `r ↦ L_{r,k}` is continuous in trace norm on `[0, 1)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1163-L1215
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1163-L1215

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem tendsto_traceNorm_holL (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun s => traceNorm (holL G k s - holL G k r)) (𝓝[Ico 0 1] r) (𝓝 0) := by sorry
