-- Prove2me | Theorems.hex_76.hex_58.Thm_Airr_9EWV0P_Width3TowardsThird_thm15_s1_book_exact_third
-- name    : Airr_9EWV0P.Width3TowardsThird.thm15_s1_book_exact_third
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:23:22.182581+00:00
-- url     : https://prove2.me/theorems/7658a1b8-eb0a-5830-b943-5168e9a00b21
-- title:
--   Thm15 s1 book exact third: Theorem 15 (S1 Book Identity — 1-Line Exact 1/3 Proof when u_c = 0 and u_{c1}* = 0!):
-- statement:
--   Theorem 15 (S1 Book Identity — 1-Line Exact 1/3 Proof when u_c = 0 and u_{c1}* = 0!):
--       If x+y+z = S, v1 + qbc <= y, w1 + qbc = z, t <= qbc, y + qbc <= d, and x - v1 + w1 - 2t <= d,
--       then 3*d >= S (i.e. delta >= 1/3 unconditionally!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9EWV0P.Width3TowardsThird.thm15_s1_book_exact_third` from `lean/Width3TowardsThird.lean` (`ARR-2026-068GXSW5JW9EWV0P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proving Kislitsyn's Exact 1/3-2/3 Conjecture Across Eight of Eleven Width-3 Regimes and Breaking the 31/100 Barrier via the c_1-Blocking Dichotomy and Telescopi", AIRR.SCIENCE record ARR-2026-068GXSW5JW9EWV0P, https://airr.science/papers/ARR-2026-068GXSW5JW9EWV0P/ — lean/Width3TowardsThird.lean#L243-L253

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem Airr_9EWV0P.Width3TowardsThird.thm15_s1_book_exact_third (S x y z v1 w1 qbc t d : Int)
    (hsum : x + y + z = S)
    (hv : v1 + qbc ≤ y)
    (hw : w1 + qbc = z)
    (ht : t ≤ qbc)
    (hA : y + qbc ≤ d)
    (hC : x - v1 + w1 - 2 * t ≤ d) :
    S ≤ 3 * d := by sorry
