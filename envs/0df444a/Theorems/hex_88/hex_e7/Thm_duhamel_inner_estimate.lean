-- Prove2me | Theorems.hex_88.hex_e7.Thm_duhamel_inner_estimate
-- name    : duhamel_inner_estimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:24:41.232603+00:00
-- url     : https://prove2.me/theorems/88e7684c-43b7-5366-a81d-1af901ed2af2
-- title:
--   duhamel inner estimate: duhamel inner estimate
-- statement:
--   **Duhamel estimate.** For a `C¹` curve `G` in a Hilbert space on `[0, b]` with
--   `Λ = ∫₀ᵇ ‖G'‖`: `‖G b - G 0‖ ≤ Λ` and `|Im ⟪G 0, G b⟫ - Im ∫₀ᵇ ⟪G, G'⟫| ≤ Λ²`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L9043-L9096
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L9043-L9096

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex

theorem duhamel_inner_estimate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {G G' : ℝ → H} {b : ℝ} (hb : 0 ≤ b) (hG : ContinuousOn G (Icc 0 b))
    (hG' : ContinuousOn G' (Icc 0 b)) (hd : ∀ t ∈ Ioo 0 b, HasDerivAt G (G' t) t) :
    ‖G b - G 0‖ ≤ ∫ t in (0 : ℝ)..b, ‖G' t‖ ∧
      |(⟪G 0, G b⟫_ℂ).im - (∫ t in (0 : ℝ)..b, ⟪G t, G' t⟫_ℂ).im| ≤
        (∫ t in (0 : ℝ)..b, ‖G' t‖) ^ 2 := by sorry
