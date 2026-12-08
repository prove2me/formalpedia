-- Prove2me | Theorems.hex_6a.hex_11.Thm_SignedGraphDnSNFCore_neg_star_switching_sym
-- name    : SignedGraphDnSNFCore.neg_star_switching_sym
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:51:18.973234+00:00
-- url     : https://prove2.me/theorems/6a11c8b7-3d2c-59a1-b60a-41b3e1128bc5
-- title:
--   Neg star switching sym: Exact switching symmetry of (K_n, S_r^-) under switching the star center vertex:
-- statement:
--   Exact switching symmetry of (K_n, S_r^-) under switching the star center vertex:
--       r * (n - 1 - r) = (n - 1 - r) * r.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedGraphDnSNFCore.neg_star_switching_sym` from `src/lean/SignedGraphDnSNFCore.lean` (`ARR-2026-7YV0F013W59C39YP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians and Incidence Matrices: D_n-Lattice Edge-Down Rigidity, Canonical Double-Cover Extensions, Sign", AIRR.SCIENCE record ARR-2026-7YV0F013W59C39YP, https://airr.science/papers/ARR-2026-7YV0F013W59C39YP/ â€” src/lean/SignedGraphDnSNFCore.lean#L62-L66

theorem SignedGraphDnSNFCore.neg_star_switching_sym (n r : Nat) :
    r * (n - 1 - r) = (n - 1 - r) * r := by sorry
