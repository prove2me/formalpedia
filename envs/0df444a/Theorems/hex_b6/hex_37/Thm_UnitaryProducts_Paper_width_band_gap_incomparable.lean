-- Prove2me | Theorems.hex_b6.hex_37.Thm_UnitaryProducts_Paper_width_band_gap_incomparable
-- name    : UnitaryProducts.Paper.width_band_gap_incomparable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:26:55.681275+00:00
-- url     : https://prove2.me/theorems/b637c7b8-80bc-5d9b-b80b-076d94a32e1f
-- title:
--   Paper: width band gap incomparable
-- statement:
--   Supports "a width hypothesis on $H$ that by itself neither implies nor follows from eigenphase
--   gaps of a band of its sampled exponentials" (§1.2, the fourth difference from prior work).
--   (i) A zero sample meets the width hypothesis at every width `w ≥ 0`, but no band of its
--   exponential has a positive eigenphase gap.
--   (ii) The sample `diag(0,7)` has eigenvalue differences exceeding every width `w < 2π`, but the
--   band of its exponential at the eigenvalue `0` has a positive eigenphase gap.
--
--   Reading the statement against the paper:
--   * A sample $h$ stands for $(T/N)H(j/N)$. The eigenphases of $e^{-ih}$ are the eigenvalues of
--     $h$, and `finiteEigenphaseGap` measures their distance along the circle,
--     $\min_k |\theta - \phi + 2\pi k|$, as the `AddCircle (2π)` norm.
--   * In (i) the gap part is vacuous for $d \le 1$ (there is no proper band); it has content for every
--     $d \ge 2$. Stronger than the paper's setting: (i) holds for every $d$, with no $d \ge 1$.
--   * In (ii), $7 > 2\pi$ gives the width violation, and the band $\{0\}$ has eigenphase gap
--     $7 - 2\pi > 0$.
--
--   The proof: (i) every eigenvalue of the zero sample is `0`; (ii) the eigenvalues of `diag(0,7)`
--   are `0` and `7`, $2\pi < 7$, and $0 - 7 \notin 2\pi\mathbb Z$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/WidthAndGap.lean#L45-L98
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/WidthAndGap.lean#L45-L98

module
public import Definitions.hex_15.hex_65.Def_UnitaryProducts_Spectral_SampledWidth
public import Definitions.hex_d4.hex_e6.Def_UnitaryProducts_Spectral_BandTransfer
public import Definitions.hex_86.hex_f2.Def_UnitaryProducts_Spectral_WidthAndGap
set_option autoImplicit true
@[expose] public section
public section
open Real Set Matrix
noncomputable section
open UnitaryProducts UnitaryProducts.Paper

theorem UnitaryProducts.Paper.width_band_gap_incomparable :
    (∀ (d : ℕ) (h : Matrix (Fin d) (Fin d) ℂ) (hh : h.IsHermitian), h = 0 →
      (∀ w : ℝ, 0 ≤ w → ∀ p q, |hh.eigenvalues p - hh.eigenvalues q| ≤ w) ∧
      ∀ (S : Finset (Fin d)) (hS : S.Nonempty) (hR : Sᶜ.Nonempty),
        finiteEigenphaseGap hh.eigenvalues S hS hR = 0) ∧
    (∃ (hh : (diagonal ![(0:ℂ), 7]).IsHermitian),
      (∀ w : ℝ, w < 2*π → ∃ p q, w < |hh.eigenvalues p - hh.eigenvalues q|) ∧
      ∃ (S : Finset (Fin 2)) (hS : S.Nonempty) (hR : Sᶜ.Nonempty),
        0 < finiteEigenphaseGap hh.eigenvalues S hS hR) := by sorry
