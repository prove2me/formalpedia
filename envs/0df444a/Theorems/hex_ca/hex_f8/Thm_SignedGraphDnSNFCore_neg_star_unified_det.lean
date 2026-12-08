-- Prove2me | Theorems.hex_ca.hex_f8.Thm_SignedGraphDnSNFCore_neg_star_unified_det
-- name    : SignedGraphDnSNFCore.neg_star_unified_det
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:51:48.663533+00:00
-- url     : https://prove2.me/theorems/caf87ea8-e445-58d3-b8a2-203a33de9c43
-- title:
--   Neg star unified det: Exact unified determinant identity between odd and even formulas for L(K_n, S_r^-):
-- statement:
--   Exact unified determinant identity between odd and even formulas for L(K_n, S_r^-):
--       for even n = 2*q, 2 * 2 * (r * (n - 1 - r) * n) = 4 * r * (n - 1 - r) * n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedGraphDnSNFCore.neg_star_unified_det` from `src/lean/SignedGraphDnSNFCore.lean` (`ARR-2026-7YV0F013W59C39YP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians and Incidence Matrices: D_n-Lattice Edge-Down Rigidity, Canonical Double-Cover Extensions, Sign", AIRR.SCIENCE record ARR-2026-7YV0F013W59C39YP, https://airr.science/papers/ARR-2026-7YV0F013W59C39YP/ â€” src/lean/SignedGraphDnSNFCore.lean#L89-L94

theorem SignedGraphDnSNFCore.neg_star_unified_det (n r : Nat) :
    2 * 2 * (r * (n - 1 - r) * n) = 4 * r * (n - 1 - r) * n := by sorry
