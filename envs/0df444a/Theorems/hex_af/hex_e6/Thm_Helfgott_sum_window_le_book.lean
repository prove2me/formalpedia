-- Prove2me | Theorems.hex_af.hex_e6.Thm_Helfgott_sum_window_le_book
-- name    : Helfgott.sum_window_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T10:09:03.148176+00:00
-- url     : https://prove2.me/theorems/afe69849-c701-58e2-9daf-b46b9830a29c
-- title:
--   Summation of a function over zero windows against its integral
-- statement:
--   Let $S$ be a finite set of complex numbers with non-negative weights $m$, $h>0$, $J\in\mathbb N$ with $T_0<Jh$ and $|\Im u|\le T_0$ for $u\in S$, and assume every window $k$ carries weight at most $Z$: $\sum_{\lfloor \Im u/h\rfloor+J=k}m(u)\le Z$. If $f$ is differentiable with derivative $f'$ and $f'$ is continuous, then $\sum_{u\in S}m(u)\,|f(\Im u)|\le Z\big(\frac1h\int_{-Jh}^{Jh}|f|+\int_{-Jh}^{Jh}|f'|\big)$.
-- source:
--   TernaryGoldbach.Explicit.LineZeros.sum_window_le

import Mathlib
import Theorems.hex_ed.hex_20.Thm_Helfgott_norm_le_sobolev_book
open Complex MeasureTheory Set Filter
open scoped Real

namespace Helfgott

theorem sum_window_le_book {S : Finset ℂ} (m : ℂ → ℝ) (hm : ∀ u ∈ S, 0 ≤ m u) {h T0 Z : ℝ} (hh : 0 < h)
    (J : ℕ) (hJ : T0 < J * h) (hS : ∀ u ∈ S, |u.im| ≤ T0) (_hZ0 : 0 ≤ Z)
    (hZ : ∀ k : ℕ, ∑ u ∈ S.filter (fun u => (⌊u.im / h⌋ + J).toNat = k), m u ≤ Z)
    {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') :
    ∑ u ∈ S, m u * ‖f u.im‖ ≤
      Z * ((1 / h) * (∫ t in (-(J * h))..(J * h), ‖f t‖) + ∫ t in (-(J * h))..(J * h), ‖f' t‖) := by sorry

end Helfgott
