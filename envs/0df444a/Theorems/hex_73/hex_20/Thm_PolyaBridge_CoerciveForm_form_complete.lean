-- Prove2me | Theorems.hex_73.hex_20.Thm_PolyaBridge_CoerciveForm_form_complete
-- name    : PolyaBridge.CoerciveForm.form_complete
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:01:33.072776+00:00
-- url     : https://prove2.me/theorems/73207ea7-6e67-5039-bd82-500fc995d4fb
-- title:
--   Coercive Form: form complete
-- statement:
--   The sequential closed-form criterion: an L² limit of a form-Cauchy sequence
--   belongs to the form domain, and convergence also holds in form energy.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5101-L5117
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5101-L5117

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.CoerciveForm
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
omit [CompleteSpace H]

theorem PolyaBridge.CoerciveForm.form_complete (J : V →L[ℝ] H) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (u : ℕ → V) (f : H)
    (huf : Filter.Tendsto (fun n => J (u n)) Filter.atTop (𝓝 f))
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      B (u m - u n) (u m - u n) < ε) :
    ∃ v : V, J v = f ∧
      Filter.Tendsto (fun n => B (u n - v) (u n - v)) Filter.atTop (𝓝 0) := by sorry
