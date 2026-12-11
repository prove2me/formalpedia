-- Prove2me | Theorems.hex_5b.hex_57.Thm_SchattenCrouzeix_odd_schatten_parity_strict
-- name    : SchattenCrouzeix.odd_schatten_parity_strict
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:43:53.609137+00:00
-- url     : https://prove2.me/theorems/5b57d9fe-500a-5346-94f4-0de5a67d6c39
-- title:
--   Odd schatten parity strict: Theorem 2.1(c): Strict odd-dimension parity deficit for ALL integer exponents q >= 2:
-- statement:
--   Theorem 2.1(c): Strict odd-dimension parity deficit for ALL integer exponents q >= 2:
--       m * 2^q + 1 < (2*m + 1) * 2^(q - 1) for every m >= 0 and q >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchattenCrouzeix.odd_schatten_parity_strict` from `src/lean/SchattenCrouzeixCore.lean` (`ARR-2026-0CWGGAA55A87XAZ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schatten-q Crouzeix Constants and the Hilbert-Schmidt Phase Transition: Universal Conformal Majorization on M_2(C), Odd-Even Clifford Parity Staircases, and Dou", AIRR.SCIENCE record ARR-2026-0CWGGAA55A87XAZ9, https://airr.science/papers/ARR-2026-0CWGGAA55A87XAZ9/ (DOI: 10.5281/zenodo.24641762) — src/lean/SchattenCrouzeixCore.lean#L62-L80

import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9

open SchattenCrouzeix

theorem SchattenCrouzeix.odd_schatten_parity_strict (m q : Nat) (hq : 2 ≤ q) :
    m * 2 ^ q + 1 < (2 * m + 1) * 2 ^ (q - 1) := by sorry
