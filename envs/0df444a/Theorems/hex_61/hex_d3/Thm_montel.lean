-- Prove2me | Theorems.hex_61.hex_d3.Thm_montel
-- name    : montel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:16:01.926257+00:00
-- url     : https://prove2.me/theorems/61d3764f-e405-5b03-b29e-59eb093d6c68
-- title:
--   montel: montel
-- statement:
--   **Montel's theorem.** A family of holomorphic functions on an open set `U`, bounded by `1`
--   on `U`, converges locally uniformly on `U` along any ultrafilter.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2387-L2414
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2387-L2414

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set

theorem montel {ι : Type*} (l : Ultrafilter ι) {F : ι → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ i, DifferentiableOn ℂ (F i) U) (hb : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ 1) :
    ∃ f : ℂ → ℂ, TendstoLocallyUniformlyOn F f (l : Filter ι) U := by sorry
