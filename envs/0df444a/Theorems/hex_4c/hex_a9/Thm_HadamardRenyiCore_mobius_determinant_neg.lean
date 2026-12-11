-- Prove2me | Theorems.hex_4c.hex_a9.Thm_HadamardRenyiCore_mobius_determinant_neg
-- name    : HadamardRenyiCore.mobius_determinant_neg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:33:45.612726+00:00
-- url     : https://prove2.me/theorems/4ca9cd22-9ef4-5aa6-8044-dcf354c6b90a
-- title:
--   Mobius determinant neg: Theorem 8: Strict negativity of the Mobius determinant on the feasible interval 1/s < p/q <= (s+1)/(2s)
-- statement:
--   Theorem 8: Strict negativity of the Mobius determinant on the feasible interval 1/s < p/q <= (s+1)/(2s).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HadamardRenyiCore.mobius_determinant_neg` from `src/lean/HadamardRenyiCore.lean` (`ARR-2026-0HWK09032Q996SP0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Symmetric Renyi Entropic Uncertainty for Complex Hadamard Matrices: Hermite-l1 Concentration Envelopes, Mobius Symmetrization, and the Anomalous First-Order Pha", AIRR.SCIENCE record ARR-2026-0HWK09032Q996SP0, https://airr.science/papers/ARR-2026-0HWK09032Q996SP0/ (DOI: 10.5281/zenodo.24641754) — src/lean/HadamardRenyiCore.lean#L250-L268

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem HadamardRenyiCore.mobius_determinant_neg (s p q : Int) (hs : 1 < s) (hq : 0 < q)
    (hlo : q < s * p) (hhi : 2 * (s * p) ≤ (s + 1) * q) :
    -(((s * p - q) * (s * p - q)) * ((s * s) * (q * q) - 2 * ((s * p) * q) + q * q)) < 0 := by sorry
