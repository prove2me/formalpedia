-- Prove2me | Theorems.hex_af.hex_5b.Thm_tail_integral_scale_ge
-- name    : tail_integral_scale_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:51:29.010054+00:00
-- url     : https://prove2.me/theorems/af5be37f-9152-5ecc-b5e2-58e9a800b6cd
-- title:
--   tail integral scale ge: tail integral scale ge
-- statement:
--   Uniform positivity of the tail integrals of the rescaled maps `G_s`, `3/4 ≤ s ≤ 1`, for
--   wave numbers `k'` near `k`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3592-L3636
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3592-L3636

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable {G : ℂ → ℂ} (k : ℝ)

theorem tail_integral_scale_ge (hG : DifferentiableOn ℂ G (ball 0 1))
    (hinj : InjOn G (ball 0 1)) (hk : 0 < k) (m : ℕ) :
    ∃ c > 0, ∃ η > 0, ∀ s : ℝ, 3 / 4 ≤ s → s ≤ 1 → ∀ k' : ℝ, |k' - k| < η →
      ENNReal.ofReal c ≤ ∫⁻ r in Ico 0 1, spectralTail m (holL (fun z => G ((s : ℂ) * z)) k' r) := by sorry
