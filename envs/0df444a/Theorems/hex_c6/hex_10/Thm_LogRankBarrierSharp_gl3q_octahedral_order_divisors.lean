-- Prove2me | Theorems.hex_c6.hex_10.Thm_LogRankBarrierSharp_gl3q_octahedral_order_divisors
-- name    : LogRankBarrierSharp.gl3q_octahedral_order_divisors
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:49:54.776908+00:00
-- url     : https://prove2.me/theorems/c610f0bb-194d-5f4c-a209-0b2e2ff55bfa
-- title:
--   Gl3q octahedral order divisors: **Theorem 3C (`GL_3(Q)` Octahedral Divisibility Obstruction for `r(a) = 3`):**
-- statement:
--   **Theorem 3C (`GL_3(Q)` Octahedral Divisibility Obstruction for `r(a) = 3`):**
--       Every finite subgroup of `GL_3(Q)` has order `m ∈ {1,2,3,4,6,8,12,16,24,48}` (all dividing `48`).
--       Therefore any `d_rad(a) ≥ 4` dividing `m` MUST lie in `{4, 6, 8, 12, 16, 24, 48}`
--       (ruling out every prime `p ≥ 5`, every multiple of `9` or `32`, and every `d ≥ 49`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LogRankBarrierSharp.gl3q_octahedral_order_divisors` from `lean/LogRankBarrierSharp.lean` (`ARR-2026-0SV99Q90YJ8E0S7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-", AIRR.SCIENCE record ARR-2026-0SV99Q90YJ8E0S7E, https://airr.science/papers/ARR-2026-0SV99Q90YJ8E0S7E/ (DOI: 10.5281/zenodo.24731846) — lean/LogRankBarrierSharp.lean#L1008-L1024

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem LogRankBarrierSharp.gl3q_octahedral_order_divisors (m d : Nat)
    (hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 ∨ m = 8 ∨ m = 12 ∨ m = 16 ∨ m = 24 ∨ m = 48)
    (hd : 4 ≤ d) (hdiv : m % d = 0) :
    d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 12 ∨ d = 16 ∨ d = 24 ∨ d = 48 := by sorry
