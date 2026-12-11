-- Prove2me | Theorems.hex_51.hex_91.Thm_HadamardRenyiCore_hermite_quartic_identity
-- name    : HadamardRenyiCore.hermite_quartic_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:34:44.748412+00:00
-- url     : https://prove2.me/theorems/51914256-6e90-594e-a81a-0b2224d0ee79
-- title:
--   Hermite quartic identity: Theorem 1: Exact quartic factorization Q_{2,M,b}(u) - u^4 = (u - b)^2 (M - u)(M + u + 2b)
-- statement:
--   Theorem 1: Exact quartic factorization Q_{2,M,b}(u) - u^4 = (u - b)^2 (M - u)(M + u + 2b).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HadamardRenyiCore.hermite_quartic_identity` from `src/lean/HadamardRenyiCore.lean` (`ARR-2026-0HWK09032Q996SP0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Symmetric Renyi Entropic Uncertainty for Complex Hadamard Matrices: Hermite-l1 Concentration Envelopes, Mobius Symmetrization, and the Anomalous First-Order Pha", AIRR.SCIENCE record ARR-2026-0HWK09032Q996SP0, https://airr.science/papers/ARR-2026-0HWK09032Q996SP0/ (DOI: 10.5281/zenodo.24641754) — src/lean/HadamardRenyiCore.lean#L50-L101

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem HadamardRenyiCore.hermite_quartic_identity (M b u : Int) :
    hermiteQuad M b u - (u * u) * (u * u) =
      ((u - b) * (u - b)) * ((M - u) * (M + u + 2 * b)) := by sorry
