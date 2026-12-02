-- Prove2me | Theorems.hex_87.hex_4f.Thm_UnitaryProducts_Paper_jrs_coefficient_tracked_exactGap
-- name    : UnitaryProducts.Paper.jrs_coefficient_tracked_exactGap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:39:22.42839+00:00
-- url     : https://prove2.me/theorems/874fae26-8ef8-5947-9776-8c93ca4e3bcf
-- title:
--   Paper: jrs coefficient tracked exact Gap
-- statement:
--   Supports the hypothesis "spectral gap $\Gamma(H(s))>0$ continuous in $s$" in the application
--   after
--   Example 3.7 (and in the Jansen–Ruskai–Seiler instance of the transfer paragraph in Section 4.2):
--   for a $C^2$ Hermitian
--   family $H$ with a band of $m$
--   eigenvalues, the exact gap, if continuous on $[0,1]$, is an admissible gap bound $g = \Gamma$ in
--   the hypothesis bundle `jrsCoefficientTracked` behind $J_m(H)$.
--
--   Reading the statement against the paper:
--   * `exactGap F hF B s` is $\Gamma(\tilde H(s))$; its junk value `0` is excluded on $[0,1]$ by
--     `hband` and `hout`.
--   * `hout` (an eigenvalue outside `B s` at every $s$) is the properness of the band in
--     Definition 2.5.
--   * Positivity of $\Gamma$, which the paper assumes, is derived here. Continuity (`hcont`) is
--     assumed, as in the paper.
--   * Stronger than the paper's setting: no $d\ge1$.
--   * `(jrsCoefficientTracked F hF m g B).1` is the bundle: $C^2$, $g$ continuous, $0 < g \le$ every
--     distance from an eigenvalue in the band to one outside, and the band
--     (`jrs_coefficient_tracked_band`).
--
--   The proof unpacks the bundle with `jrs_coefficient_tracked_band`, takes positivity from
--   `exactGap_pos_gb` and the lower-bound clause from `exactGap_le_gb`, and passes the $C^2$ and
--   continuity hypotheses through.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/TrackedBandGap.lean#L114-L122
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/TrackedBandGap.lean#L114-L122

module
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_76.hex_21.Def_UnitaryProducts_Spectral_TrackedBandGap
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.jrs_coefficient_tracked_exactGap (F : ℝ → 𝕄)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian) (m : ℕ) (B : ℝ → Set ℝ)
    (hC : ContDiffOn ℝ 2 F (Icc 0 1)) (hband : (band F hF m B).1)
    (hout : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∃ i, (hF s hs).eigenvalues i ∉ B s)
    (hcont : ContinuousOn (exactGap F hF B) (Icc 0 1)) :
    (jrsCoefficientTracked F hF m (exactGap F hF B) B).1 := by sorry
