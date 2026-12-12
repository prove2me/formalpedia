-- Prove2me | Theorems.hex_b4.hex_04.Thm_HypercubeBirkhoffGapV3_int_pow_pos
-- name    : HypercubeBirkhoffGapV3.int_pow_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:27:25.14466+00:00
-- url     : https://prove2.me/theorems/b404a6c7-c2d1-5a1f-91ac-4d787ad3417d
-- title:
--   Int pow pos: Theorem 4c (Exact Three-Way Sylvester Inertia Dichotomy of `kronEig`):
-- statement:
--   Theorem 4c (Exact Three-Way Sylvester Inertia Dichotomy of `kronEig`):
--       1. Exact parity count: for every `L >= 1`, the number of even-cardinality subsets of `{0..L-1}` equals
--          the number of odd-cardinality subsets, both equal to `2^(L-1)` (proved via the bijection `S ↦ S XOR 2^(L-1)`!).
--       2. Exact spectral sign dichotomy of `kronEig a b S L = (a + b)^(L - |S|) * (a - b)^|S|` for `a > 0, b > 0`:
--          - Ferromagnetic (`b < a`): `0 < kronEig a b S L` for EVERY `S` (inertia `(2^L, 0, 0)`)!
--          - Zero coupling (`a = b`): `kronEig = (2*a)^L > 0` if `|S| = 0`, else `0` (exact rank 1, inertia `(1, 0, 2^L - 1)`)!
--          - Antiferromagnetic (`a < b`): `0 < kronEig a b S L` iff `|S|` is even (`2^(L-1)` modes),
--            and `kronEig a b S L < 0` iff `|S|` is odd (`2^(L-1)` modes) -> exact balanced inertia `(2^(L-1), 2^(L-1), 0)`
--            for EVERY strictly positive source weight `w > 0` by Sylvester congruence `S = D K D`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeBirkhoffGapV3.int_pow_pos` from `src/lean/HypercubeBirkhoffGapV3.lean` (`ARR-2026-1A608PTGTC9XX9JZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels", AIRR.SCIENCE record ARR-2026-1A608PTGTC9XX9JZ, https://airr.science/papers/ARR-2026-1A608PTGTC9XX9JZ/ (DOI: 10.5281/zenodo.24659600) — src/lean/HypercubeBirkhoffGapV3.lean#L1043-L1055

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem HypercubeBirkhoffGapV3.int_pow_pos (x : Int) (hx : 0 < x) (n : Nat) : 0 < x ^ n := by sorry
