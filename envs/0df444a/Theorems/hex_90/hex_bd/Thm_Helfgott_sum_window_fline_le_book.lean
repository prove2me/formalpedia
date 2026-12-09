-- Prove2me | Theorems.hex_90.hex_bd.Thm_Helfgott_sum_window_fline_le_book
-- name    : Helfgott.sum_window_fline_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T11:25:18.309736+00:00
-- url     : https://prove2.me/theorems/90bd94fa-2852-599a-adab-cfdaed3ae2cd
-- title:
--   Window sums against the critical line, Gaussian smoothing
-- statement:
--   Let $\eta(v)=v^2e^{-v^2/2}$ and $F(t)=\mathcal F\Phi(t/2\pi)$ its Mellin transform on $\Re s=1/2$, $F'$ its derivative. The node bundles the critical-line package: (i) $\Phi(u)=e^{-u/2}\eta(e^{-u})$ satisfies `PlancherelData` with $C=6$, $c=1$; (ii) $\int|F|^2\le2\pi\cdot0.6647$ and $\int|F'|^2\le2\pi\cdot0.1707$; (iii) $|F|^2$ and $|F'|^2$ are integrable; (iv) for weights $m\ge0$ on a finite set with $|\Im u|\le T_0<hJ$ and at most $Z$ per window of width $h$, $\sum m_u|F(\Im u)|\le Z(\frac1h\sqrt{2\pi\cdot0.6647\cdot2Jh}+\sqrt{2\pi\cdot0.1707\cdot2Jh})$.
-- source:
--   TernaryGoldbach.Explicit.LineZeros.sum_window_fline_le

import Mathlib
import Definitions.hex_79.hex_84.Def_Helfgott_PhiG
import Definitions.hex_94.hex_32.Def_Helfgott_Flines
import Definitions.hex_18.hex_ab.Def_Helfgott_etaG
import Definitions.hex_61.hex_8b.Def_Helfgott_etaSq
open Complex MeasureTheory Set Filter FourierTransform Real
open scoped Real ContDiff SchwartzMap

namespace Helfgott

theorem sum_window_fline_le_book {S : Finset ℂ} (m : ℂ → ℝ) (hm : ∀ u ∈ S, 0 ≤ m u) {h T0 Z : ℝ}
    (hh : 0 < h) (hT0 : 0 ≤ T0) (J : ℕ) (hJ : T0 < J * h) (hS : ∀ u ∈ S, |u.im| ≤ T0)
    (hZ0 : 0 ≤ Z)
    (hZ : ∀ k : ℕ, ∑ u ∈ S.filter (fun u => (⌊u.im / h⌋ + J).toNat = k), m u ≤ Z) :
    PlancherelData etaG 6 1 ∧
    (∫ t, ‖flineG etaG t‖ ^ 2 ≤ 2 * π * 0.6647) ∧
    (∫ t, ‖flineDG etaG t‖ ^ 2 ≤ 2 * π * 0.1707) ∧
    (Integrable fun t => ‖flineG etaG t‖ ^ 2) ∧
    (Integrable fun t => ‖flineDG etaG t‖ ^ 2) ∧
    (∑ u ∈ S, m u * ‖flineG etaG u.im‖ ≤
      Z * ((1 / h) * √(2 * π * 0.6647 * (2 * (J * h))) +
        √(2 * π * 0.1707 * (2 * (J * h)))))  := by sorry

end Helfgott
