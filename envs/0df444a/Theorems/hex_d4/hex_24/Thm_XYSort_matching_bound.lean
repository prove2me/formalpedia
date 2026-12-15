-- Prove2me | Theorems.hex_d4.hex_24.Thm_XYSort_matching_bound
-- name    : XYSort.matching_bound
-- status  : Proved
-- author  : @orz
-- created : 2026-12-15T19:40:13.114784+00:00
-- url     : https://prove2.me/theorems/d4243f3f-0fb5-5b5e-a01b-a8a551320de4
-- title:
--   Lemma 6.2 — Sparse scales in the sum table
-- statement:
--   If each scale occurs on at most $n/(4r^2)$ matched endpoints in every row and column, then $r$ times the number of matched endpoints is at most $16n^2\lceil\log_2 n\rceil$.
-- source:
--   https://zamir.prof/pub/xysort.pdf

import Definitions.hex_20.hex_9f.Def_XYMatching

namespace XYSort
theorem matching_bound {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (A B : Fin n → ℤ) (f : Cell n → Cell n) (hf : Function.Involutive f)
    (hv : ∀ e ∈ active f, val A B e ≠ val A B (f e))
    (hs : sparse f (color A B f) r) :
    r * (active f).card ≤ 16 * n^2 * Nat.clog 2 n := by sorry
end XYSort
