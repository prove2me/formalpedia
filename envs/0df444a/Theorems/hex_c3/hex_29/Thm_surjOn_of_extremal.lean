-- Prove2me | Theorems.hex_c3.hex_29.Thm_surjOn_of_extremal
-- name    : surjOn_of_extremal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:16:46.112582+00:00
-- url     : https://prove2.me/theorems/c329ce3c-875d-5369-b32a-9cc4920c553f
-- title:
--   surj On of extremal: surj On of extremal
-- statement:
--   An extremal admissible map is onto the unit disk.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2742-L2810
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2742-L2810

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set

theorem surjOn_of_extremal {Ω : Set ℂ} (hΩ : IsOpen Ω) [SimplyConnectedSpace Ω] {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) {f : ℂ → ℂ} (hf : Admissible Ω z₀ f)
    (hmax : ∀ g, Admissible Ω z₀ g → ‖deriv g z₀‖ ≤ ‖deriv f z₀‖) :
    SurjOn f Ω (ball 0 1) := by sorry
