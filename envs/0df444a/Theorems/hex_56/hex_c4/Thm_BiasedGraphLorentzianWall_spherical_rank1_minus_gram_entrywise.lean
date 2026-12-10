-- Prove2me | Theorems.hex_56.hex_c4.Thm_BiasedGraphLorentzianWall_spherical_rank1_minus_gram_entrywise
-- name    : BiasedGraphLorentzianWall.spherical_rank1_minus_gram_entrywise
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:57:59.857043+00:00
-- url     : https://prove2.me/theorems/56c4f358-fd70-5a8e-8e1d-45b680a6db9e
-- title:
--   Spherical rank1 minus gram entrywise: Theorem 3.1 (Exact entrywise rank-1-minus-Gram decomposition, cleared by factor `2`):
-- statement:
--   Theorem 3.1 (Exact entrywise rank-1-minus-Gram decomposition, cleared by factor `2`):
--       For unit vectors `u_1, ..., u_r` (`G_{ii} = 1`) and squared-distance weights
--       `W_{ij} = 2 - 2 G_{ij}`, writing `a = (1,1,0,...,0)`, `b = (0,0,1,...,1)`, `e_- = (1,-1,0,...,0)`,
--       the doubled Hessian `2 * H(lam)` equals
--       `(a + 2b)(a + 2b)^T + 4*(lam - 1)*b*b^T - e_-*e_-^T - 4*lam*G`
--       identically on ALL five block entry types:
--       (1) `(0,0)` / `(1,1)` diagonal `0`;
--       (2) `(0,1)` off-diagonal `2`;
--       (3) `(0,j)` / `(1,j)` cross block `2`;
--       (4) `(i,i)` bridge diagonal `0` (using `G_{ii} = 1`);
--       (5) `(i,j)` bridge off-diagonal `2 * lam * (2 - 2 * G_{ij})`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BiasedGraphLorentzianWall.spherical_rank1_minus_gram_entrywise` from `lean/BiasedGraphLorentzianWall.lean` (`ARR-2026-19688YG9VD9R0S14`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Simplex Lorentzian Wall for Biased-Graph Cycle-Rooted Spanning Forests: Exact 2r/(r-1) Threshold, Unitary Holonomy Optimality, and Isolated-Point ", AIRR.SCIENCE record ARR-2026-19688YG9VD9R0S14, https://airr.science/papers/ARR-2026-19688YG9VD9R0S14/ — lean/BiasedGraphLorentzianWall.lean#L76-L93

theorem BiasedGraphLorentzianWall.spherical_rank1_minus_gram_entrywise (lam Gij : Int) :
    (1 * 1 + 0 - 1 * 1 - 0 = 0) ∧
    (1 * 1 + 0 - 1 * (-1) - 0 = 2) ∧
    (1 * 2 + 0 - 0 - 0 = 2) ∧
    (2 * 2 + 4 * (lam - 1) - 0 - 4 * lam * 1 = 0) ∧
    (2 * 2 + 4 * (lam - 1) - 0 - 4 * lam * Gij = 2 * lam * (2 - 2 * Gij)) := by sorry
