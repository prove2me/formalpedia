-- Prove2me | Theorems.hex_da.hex_77.Thm_BesselTuranWronskianV3_fa_regrouping_and_triple_zero_telescoping
-- name    : BesselTuranWronskianV3.fa_regrouping_and_triple_zero_telescoping
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:12:23.060453+00:00
-- url     : https://prove2.me/theorems/da77aaeb-7885-5c00-92c9-368ae112c50b
-- title:
--   Fa regrouping and triple zero telescoping: (3.1) Exact F_A regrouping, exact telescoping of F_A'(pi) -> 0, and exact -F_A'''(pi) series:
-- statement:
--   (3.1) Exact F_A regrouping, exact telescoping of F_A'(pi) -> 0, and exact -F_A'''(pi) series:
--       For ANY N >= 1, ANY sequence R : Nat -> Int (r_j^2), and ANY s : Nat -> Int (sin(k t)):
--         (i)   sum_{k=1}^N A_k s_k = sum_{m=1}^{N-1} R_{m-1} R_m [(m+1) s_m + m s_{m+1}] + (N+1) R_{N-1} R_N s_N;
--         (ii)  sum_{k=1}^N (-1)^k k A_k = (-1)^N N(N+1) R_{N-1} R_N  [telescopes -> 0 as N -> inf, proving F_A'(pi) = 0!];
--         (iii) sum_{k=1}^N (-1)^{k+1} k^3 A_k
--                 = sum_{m=1}^{N-1} (-1)^{m+1} (2m+1) m(m+1) R_{m-1} R_m + (-1)^{N+1} N^3 (N+1) R_{N-1} R_N.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselTuranWronskianV3.fa_regrouping_and_triple_zero_telescoping` from `src/lean/BesselTuranWronskianV3.lean` (`ARR-2026-72G1SSCNNG8YDVC2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Weighted Turán Unit-Step Monotonicity, Exact Wronskian-Chebyshev Factorization, Positive Bessel Integral Identities, and Partial Global / Unconditional pi-Local", AIRR.SCIENCE record ARR-2026-72G1SSCNNG8YDVC2, https://airr.science/papers/ARR-2026-72G1SSCNNG8YDVC2/ (DOI: 10.5281/zenodo.24659578) — src/lean/BesselTuranWronskianV3.lean#L586-L650

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem BesselTuranWronskianV3.fa_regrouping_and_triple_zero_telescoping (N : Nat) (hN : 1 ≤ N)
    (R s : Nat -> Int) :
    (sum1N N (fun k => coeffA R k * s k) =
      sum1N (N - 1) (fun m => R (m - 1) * R m * (((m + 1 : Nat) : Int) * s m + (m : Int) * s (m + 1))) +
      ((N + 1 : Nat) : Int) * R (N - 1) * R N * s N) ∧
    (sum1N N (fun k => altSign k * (k : Int) * coeffA R k) =
      altSign N * (N : Int) * ((N + 1 : Nat) : Int) * R (N - 1) * R N) ∧
    (sum1N N (fun k => altSign k * ((k : Int) * (k : Int) * (k : Int)) * coeffA R k) =
      sum1N (N - 1) (fun m =>
        altSign (m + 1) * (2 * (m : Int) + 1) * (m : Int) * ((m + 1 : Nat) : Int) * R (m - 1) * R m) +
      altSign N * ((N : Int) * (N : Int) * (N : Int)) * ((N + 1 : Nat) : Int) * R (N - 1) * R N) := by sorry
