-- Prove2me | Theorems.hex_a4.hex_f3.Thm_Gabric2026_lem_flanks
-- name    : Gabric2026.lem_flanks
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:04:55.745514+00:00
-- url     : https://prove2.me/theorems/a4f3336d-a536-5989-a9de-3b6513d4bfb8
-- title:
--   Lemma 9: |S_w(p,m)| <= 4(q-1)p(m+1)
-- statement:
--   For a rich word over q letters and 1 <= p <= m, the number of pairs (r, {a,b}) with r a palindromic factor, 1 <= |r| <= m, per(r) <= p and arb or bra a factor is at most 4(q-1)p(m+1).
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Lemma 9

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem lem_flanks (q : ℕ) (w : List (Fin q)) (hw : IsRich w) (p m : ℕ) (hp : 1 ≤ p)
    (hpm : p ≤ m) : flankCount w p m ≤ 4 * (q - 1) * p * (m + 1) := by
  sorry

end Gabric2026
