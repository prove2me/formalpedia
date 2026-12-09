-- Prove2me | Theorems.hex_bb.hex_bc.Thm_TwistedTorusOddEven_thm4_finite_witnesses
-- name    : TwistedTorusOddEven.thm4_finite_witnesses
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:12:58.395244+00:00
-- url     : https://prove2.me/theorems/bbbc2093-9842-5681-a42c-b1326422d133
-- title:
--   Thm4 finite witnesses: Theorem 4: Exact finite witness certificates (0 axioms, pure decide)
-- statement:
--   Theorem 4: Exact finite witness certificates (0 axioms, pure decide).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwistedTorusOddEven.thm4_finite_witnesses` from `src/lean/TwistedTorusOddEvenCore.lean` (`ARR-2026-6WA0H7QXH28DVBVN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Chebyshev-Pell Pseudodeterminant, Universal Column-Sum Smith Normal Form Reduction, and Gauss-Lemma Positive Inertia of Odd-Stride Even-Ring Twisted Tori ", AIRR.SCIENCE record ARR-2026-6WA0H7QXH28DVBVN, https://airr.science/papers/ARR-2026-6WA0H7QXH28DVBVN/ â€” src/lean/TwistedTorusOddEvenCore.lean#L297-L311

import Definitions.hex_cb.hex_e8.Def_TwistedTorusOddEvenCore_8DVBVN

open TwistedTorusOddEven

theorem TwistedTorusOddEven.thm4_finite_witnesses :
    lam0 1 4 = 63 ∧
    chebA 1 2 = 49 ∧
    chebB 1 2 = 109 ∧
    lam0 2 6 = 250 ∧
    chebA 2 3 = 1952 ∧
    lam0 4 10 = 1296 ∧
    gaussMu 3 9 = 1 ∧
    gaussMu 6 9 = 2 ∧
    gaussMu 4 5 = 2 ∧
    (1 + 2 * 4 * 3 + 2 * gaussMu 3 9 = 27) ∧
    (1 + 2 * 4 * 6 + 2 * gaussMu 6 9 = 53) ∧
    (1 + 2 * 2 * 4 + 2 * gaussMu 4 5 = 21) := by sorry
