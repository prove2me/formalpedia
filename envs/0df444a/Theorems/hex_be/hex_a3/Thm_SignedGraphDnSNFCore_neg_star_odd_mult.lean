-- Prove2me | Theorems.hex_be.hex_a3.Thm_SignedGraphDnSNFCore_neg_star_odd_mult
-- name    : SignedGraphDnSNFCore.neg_star_odd_mult
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:51:24.602185+00:00
-- url     : https://prove2.me/theorems/bea3ce42-8ed9-5fa8-a547-eec2873ce538
-- title:
--   Neg star odd mult: Exact odd-n multiplicity sum for L(K_n, S_r^-) (n >= 4): 3 + (n - 4) + 1 = n
-- statement:
--   Exact odd-n multiplicity sum for L(K_n, S_r^-) (n >= 4): 3 + (n - 4) + 1 = n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedGraphDnSNFCore.neg_star_odd_mult` from `src/lean/SignedGraphDnSNFCore.lean` (`ARR-2026-7YV0F013W59C39YP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians and Incidence Matrices: D_n-Lattice Edge-Down Rigidity, Canonical Double-Cover Extensions, Sign", AIRR.SCIENCE record ARR-2026-7YV0F013W59C39YP, https://airr.science/papers/ARR-2026-7YV0F013W59C39YP/ â€” src/lean/SignedGraphDnSNFCore.lean#L68-L71

theorem SignedGraphDnSNFCore.neg_star_odd_mult (n : Nat) (hn : 4 <= n) :
    3 + (n - 4) + 1 = n := by sorry
