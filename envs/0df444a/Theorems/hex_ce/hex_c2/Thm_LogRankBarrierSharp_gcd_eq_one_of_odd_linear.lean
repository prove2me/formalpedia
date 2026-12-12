-- Prove2me | Theorems.hex_ce.hex_c2.Thm_LogRankBarrierSharp_gcd_eq_one_of_odd_linear
-- name    : LogRankBarrierSharp.gcd_eq_one_of_odd_linear
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:49:24.710184+00:00
-- url     : https://prove2.me/theorems/cec2c7fb-3158-598c-9f38-3d4e7b75c825
-- title:
--   Gcd eq one of odd linear: ! ### Cluster 3: Crystallographic & Octahedral Obstructions, `GL_2(Z)`/`GL_3(Z)` Subgroups, and `r = 2` Orbits
-- statement:
--   ! ### Cluster 3: Crystallographic & Octahedral Obstructions, `GL_2(Z)`/`GL_3(Z)` Subgroups, and `r = 2` Orbits
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LogRankBarrierSharp.gcd_eq_one_of_odd_linear` from `lean/LogRankBarrierSharp.lean` (`ARR-2026-0SV99Q90YJ8E0S7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-", AIRR.SCIENCE record ARR-2026-0SV99Q90YJ8E0S7E, https://airr.science/papers/ARR-2026-0SV99Q90YJ8E0S7E/ (DOI: 10.5281/zenodo.24731846) — lean/LogRankBarrierSharp.lean#L909-L933

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem LogRankBarrierSharp.gcd_eq_one_of_odd_linear (a n c : Nat)
    (hodd : a % 2 = 1)
    (hrel : n = 2 * a + c ∨ 2 * a = n + c)
    (hc : c = 2 ∨ c = 4) : Nat.gcd a n = 1 := by sorry
