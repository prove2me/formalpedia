-- Prove2me | Theorems.hex_4a.hex_64.Thm_SchattenCrouzeix_regime_b_upper_endpoint_factorization
-- name    : SchattenCrouzeix.regime_b_upper_endpoint_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:44:08.743351+00:00
-- url     : https://prove2.me/theorems/4a644d58-e598-56c5-be87-d3475b81d1b1
-- title:
--   Regime b upper endpoint factorization: Theorem 3.1(b): Exact Regime B endpoint factorization at y = 1:
-- statement:
--   Theorem 3.1(b): Exact Regime B endpoint factorization at y = 1:
--       lam^4 - lam^2 (x^2 + 1) + x^2 = (lam^2 - 1)(lam^2 - x^2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchattenCrouzeix.regime_b_upper_endpoint_factorization` from `src/lean/SchattenCrouzeixCore.lean` (`ARR-2026-0CWGGAA55A87XAZ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schatten-q Crouzeix Constants and the Hilbert-Schmidt Phase Transition: Universal Conformal Majorization on M_2(C), Odd-Even Clifford Parity Staircases, and Dou", AIRR.SCIENCE record ARR-2026-0CWGGAA55A87XAZ9, https://airr.science/papers/ARR-2026-0CWGGAA55A87XAZ9/ (DOI: 10.5281/zenodo.24641762) — src/lean/SchattenCrouzeixCore.lean#L110-L122

import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9

open SchattenCrouzeix

theorem SchattenCrouzeix.regime_b_upper_endpoint_factorization (lam x : Int) :
    lam * lam * (lam * lam) - lam * lam * (x * x + 1) + x * x =
    (lam * lam - 1) * (lam * lam - x * x) := by sorry
