-- Prove2me | Theorems.hex_a4.hex_ac.Thm_Helfgott_odd_block_bound_book_free2
-- name    : Helfgott.odd_block_bound_book_free2
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T14:27:35.737353+00:00
-- url     : https://prove2.me/theorems/a4ac9b86-e2f3-5628-ace1-bf00fe8200be
-- title:
--   Helfgott.odd_block_bound_book (gamma-free clone)
-- statement:
--   Gamma-safe clone of Helfgott.odd_block_bound_book. The statement is unchanged; only the non-gamma numerical-numerics import is replaced by the gamma-free clone, so the theorem can be imported alongside the gamma numerical module.
-- source:
--   Automated gamma-free clone of Helfgott.odd_block_bound_book

import Mathlib
import Definitions.hex_70.hex_57.Def_V2T33_TIIDefs2_free
import Definitions.hex_8d.hex_da.Def_V2T34_TIIDefs3_free
open Real MeasureTheory

namespace Helfgott

theorem odd_block_bound_book_free2 {α x δ : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (h2α : 2 * α = a / q + δ / x + k) (hx : 0 < x) (hδ0 : δ ≠ 0) (s : Finset ℤ)
    (hodd : ∀ m ∈ s, Odd m) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hwidth : ∀ m ∈ s, ∀ m' ∈ s, |((m - m' : ℤ) : ℝ)| ≤ 2 * Δ)
    (hcond : (q + Δ) * |δ| / x ≤ 1 / q) {W' W : ℝ} (hW' : 0 ≤ W') :
    (∑ m ∈ s, ‖TernaryGoldbach.MinorArcs.primeExpSum W' W (α * m)‖ ^ 2 ≤ (W - W' + x / (|δ| * q)) * TernaryGoldbach.MinorArcs.logSqSum W' W) ∧
    (∀ R : ℝ, 1 ≤ R → R ≤ W' → q * R ^ 2 * ((q + Δ) * |δ| / x) ≤ 1 →
      Nat.totient q / q * Real.log R * ∑ m ∈ s, ‖TernaryGoldbach.MinorArcs.primeExpSum W' W (α * m)‖ ^ 2 ≤
        (W - W' + x / (|δ| * q)) * TernaryGoldbach.MinorArcs.logSqSum W' W) := by sorry

end Helfgott
