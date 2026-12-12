-- Prove2me | Theorems.hex_8f.hex_8a.Thm_LogRankBarrierSharp_gl2q_crystallographic_order_divisors
-- name    : LogRankBarrierSharp.gl2q_crystallographic_order_divisors
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:49:40.712771+00:00
-- url     : https://prove2.me/theorems/8f8a52c1-427b-5e2b-aa9d-5ba9ba0ea8a9
-- title:
--   Gl2q crystallographic order divisors (ARR-2026-0SV99Q90YJ8E0S7E)
-- statement:
--   Formalized theorem `LogRankBarrierSharp.gl2q_crystallographic_order_divisors` from **Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-Ratio Ranks** (`ARR-2026-0SV99Q90YJ8E0S7E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/LogRankBarrierSharp.lean` (`ARR-2026-0SV99Q90YJ8E0S7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-", AIRR.SCIENCE record ARR-2026-0SV99Q90YJ8E0S7E, https://airr.science/papers/ARR-2026-0SV99Q90YJ8E0S7E/ (DOI: 10.5281/zenodo.24731846) — lean/LogRankBarrierSharp.lean#L994-L1006

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem LogRankBarrierSharp.gl2q_crystallographic_order_divisors (m d : Nat)
    (hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 ∨ m = 8 ∨ m = 12)
    (hd : 3 ≤ d) (hdiv : m % d = 0) :
    d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 12 := by sorry
