-- Prove2me | Theorems.hex_58.hex_86.Thm_Helfgott_etaStar_core2_MDE_bound_book
-- name    : Helfgott.etaStar_core2_MDE_bound_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-08T16:10:41.790669+00:00
-- url     : https://prove2.me/theorems/5886b8ec-9af4-58fb-9291-ca015dfd38c6
-- title:
--   Numeric bounds on the principal, Dirichlet and non-coprime terms in the base gap
-- statement:
--   ## Numerical control of the three terms in the base gap
--
--   Let `y ≥ 10²⁵`, `1 ≤ q ≤ 3·10⁵`, `K` with `y² ≤ 2^K`, and `δ` with `|δ| ≥ 600000/(49q)`.
--   Then, with `M = 𝓕(η)(-δ)·y` the principal-character main term:
--
--   * `‖M‖/φ(q) ≤ 0.01125·y` — from `‖𝓕(η)(-δ)‖ ≤ c₀(√(π/2)/2)/(2πδ)²` (c₀ = 31.521), the lower
--     bound on `|δ|`, the bound `q/φ(q) < 5.53` (Franel-type, `Fr 300000 ≤ 5.53`) and `q ≤ 300000`;
--   * `6.2·K·log q + 1 ≤ 2·10⁻⁹·y` — the non-coprime term `D` is negligible, using `y ≥ 10²⁵`;
--   * `0 ≤ D`;
--   * `(10⁻¹⁷ + 4.7·10⁶/√y)·y ≤ (1.4874·10⁻⁶ + 10⁻¹⁷)·y` — the character-correction `E` is bounded
--     by the exponential-decay constant, using `√y ≥ 3.16·10¹²`;
--   * `0 ≤ E`.
--
--   All five are elementary real inequalities; the only input of substance is the totient bound
--   `q/φ(q) < 5.53` for `q ≤ 300000`.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/BaseGap2.lean`
--   `norm_S_etaStar_le_gap` (numerics, lines 325–400) + `Fr_300000_le`, `fourier_const_le`.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/BaseGap2.lean numerics (lines 325-400)

import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
open MeasureTheory FourierTransform
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem etaStar_core2_MDE_bound_book {y : ℝ} (hy : (1e25 : ℝ) ≤ y) {q K : ℕ} (hq : 1 ≤ q)
    (hqle : (q : ℝ) ≤ 300000) (hK : y ^ 2 ≤ 2 ^ K) {δ : ℝ}
    (hδ : (600000 : ℝ) / (49 * (q : ℝ)) ≤ |δ|) :
    (‖𝓕 (fun u => (etaU u : ℂ)) (-δ) * (y : ℂ)‖ / q.totient ≤ 0.01125 * y) ∧
    (6.2 * K * Real.log q + 1 ≤ 2e-9 * y) ∧
    (0 ≤ 6.2 * K * Real.log q + 1) ∧
    ((1e-17 + 4.7e6 / Real.sqrt y) * y ≤ (1.4874e-6 + 1e-17) * y) ∧
    (0 ≤ (1e-17 + 4.7e6 / Real.sqrt y) * y) := by sorry

end Helfgott
