-- Prove2me | Theorems.hex_52.hex_64.Thm_Helfgott_odd_block_bound_book
-- name    : Helfgott.odd_block_bound_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T04:50:29.531669+00:00
-- url     : https://prove2.me/theorems/526492e5-8a3a-5e1f-a8fc-6d7d278bbb39
-- title:
--   Helfgott.odd_block_bound_book
-- statement:
--   Let $\alpha$ satisfy $2\alpha=a/q+\delta/x+k$ with $x>0$, $\delta\ne0$, $q\ge1$, and let $s$ be a finite set of odd integers whose elements differ by at most $2\Delta$, where $(q+\Delta)|\delta|/x\le 1/q$. Then, for $W'\ge 0$, $$\sum_{m\in s}\Big|\sum_{W'<p\le W}(\log p)e(\alpha m p)\Big|^2\le\big(W-W'+x/(|\delta|q)\big)\sum_{W'<p\le W}(\log p)^2,$$ and moreover, for any $R$ with $1\le R\le W'$ and $qR^2(q+\Delta)|\delta|/x\le 1$, the same sum weighted by $\tfrac{\varphi(q)}{q}\log R$ obeys the same bound. This is the block form of the second-moment estimate behind (5.55)-(5.56): a large sieve with the $1/\varphi$-weight on $2q$ consecutive integers.

import Mathlib
import Definitions.hex_63.hex_4c.Def_V2T33_TIIDefs2
import Definitions.hex_5c.hex_81.Def_V2T34_TIIDefs3

open Real MeasureTheory

namespace Helfgott

theorem odd_block_bound_book {α x δ : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (h2α : 2 * α = a / q + δ / x + k) (hx : 0 < x) (hδ0 : δ ≠ 0) (s : Finset ℤ)
    (hodd : ∀ m ∈ s, Odd m) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hwidth : ∀ m ∈ s, ∀ m' ∈ s, |((m - m' : ℤ) : ℝ)| ≤ 2 * Δ)
    (hcond : (q + Δ) * |δ| / x ≤ 1 / q) {W' W : ℝ} (hW' : 0 ≤ W') :
    (∑ m ∈ s, ‖TernaryGoldbach.MinorArcs.primeExpSum W' W (α * m)‖ ^ 2 ≤ (W - W' + x / (|δ| * q)) * TernaryGoldbach.MinorArcs.logSqSum W' W) ∧
    (∀ R : ℝ, 1 ≤ R → R ≤ W' → q * R ^ 2 * ((q + Δ) * |δ| / x) ≤ 1 →
      Nat.totient q / q * Real.log R * ∑ m ∈ s, ‖TernaryGoldbach.MinorArcs.primeExpSum W' W (α * m)‖ ^ 2 ≤
        (W - W' + x / (|δ| * q)) * TernaryGoldbach.MinorArcs.logSqSum W' W) := by sorry

end Helfgott
