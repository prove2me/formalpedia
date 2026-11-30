-- Prove2me | Theorems.hex_c7.hex_76.Thm_holR_spec
-- name    : holR_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:51:08.605148+00:00
-- url     : https://prove2.me/theorems/c77619ff-c2a2-4cc2-afc5-3a6b0507b300
-- title:
--   hol R spec: hol R spec
-- statement:
--   The radial transport `R_r` solves its equation on `[0, 1)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L810-L815
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L810-L815

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (F : ℂ → ℂ) (k : ℝ)
variable {F}

theorem holR_spec {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hseg : ∀ r ∈ Ico (0 : ℝ) 1, (r : ℂ) ∈ U) :
    holR F k 0 = 1 ∧ ∀ r ∈ Ico 0 1,
      HasDerivWithinAt (holR F k) (coefRad F k r * holR F k r) (Ico 0 1) r := by sorry
