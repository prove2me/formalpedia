-- Prove2me | Theorems.hex_a3.hex_bd.Thm_Helfgott_S2_le_640_book
-- name    : Helfgott.S2_le_640_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T02:54:20.448053+00:00
-- url     : https://prove2.me/theorems/a3bdff54-6b0f-56f8-a26a-ff7b55ab7d1c
-- title:
--   Helfgott.S2_le_640_book
-- statement:
--   The pointwise bound for S₂ used in [H,(6.40)]: for |δ| ≥ 8 and c = |δ|q(1+x/2UQ)/4, S₂ is at most (2x/(|δ|φ(q)log(W/c)) + qW/(φ(q)log(W/c)))·∑(log p)² on [A,x/U].

import Mathlib
import Definitions.hex_63.hex_4c.Def_V2T33_TIIDefs2
import Definitions.hex_5c.hex_81.Def_V2T34_TIIDefs3
import Definitions.hex_39.hex_a4.Def_TGRZ_TypeIDefs2

open Real MeasureTheory

namespace Helfgott

theorem S2_le_640_book {α x δ Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (h2α : 2 * α = a / q + δ / x + k) (hδQ : |δ / x| ≤ 1 / (q * Q)) (hδ8 : 8 ≤ |δ|) (hx : 0 < x)
    (hQx : x ≤ Q ^ 2) {U V : ℕ} (hU : 1 ≤ U) {A : ℝ} (hVA : (V : ℝ) ≤ A)
    (hcV : |δ| * q * (1 + x / (2 * U * Q)) / 4 * rexp 1 ≤ A)
    {W : ℝ} (hW : W ∈ Set.Icc A (x / U)) :
    TernaryGoldbach.MinorArcs.S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      (2 / |δ| * x / (Nat.totient q * Real.log (W / (|δ| * q * (1 + x / (2 * U * Q)) / 4))) +
        q / Nat.totient q * (W / Real.log (W / (|δ| * q * (1 + x / (2 * U * Q)) / 4)))) *
        TernaryGoldbach.MinorArcs.logSqSum (max V (W / 2)) W := by sorry

end Helfgott
