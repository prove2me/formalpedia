-- Prove2me | Theorems.hex_c7.hex_78.Thm_SignedGraphDnSNFCore_antibalanced_clique_mult
-- name    : SignedGraphDnSNFCore.antibalanced_clique_mult
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:51:54.38184+00:00
-- url     : https://prove2.me/theorems/c7782eb1-c100-5d65-8ccf-059b40e14f09
-- title:
--   Antibalanced clique mult: Anti-balanced complete graph (K_n, -) multiplicity sum for n >= 3:
-- statement:
--   Anti-balanced complete graph (K_n, -) multiplicity sum for n >= 3:
--       1 + (n - 2) + 1 = n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedGraphDnSNFCore.antibalanced_clique_mult` from `src/lean/SignedGraphDnSNFCore.lean` (`ARR-2026-7YV0F013W59C39YP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians and Incidence Matrices: D_n-Lattice Edge-Down Rigidity, Canonical Double-Cover Extensions, Sign", AIRR.SCIENCE record ARR-2026-7YV0F013W59C39YP, https://airr.science/papers/ARR-2026-7YV0F013W59C39YP/ â€” src/lean/SignedGraphDnSNFCore.lean#L96-L100

theorem SignedGraphDnSNFCore.antibalanced_clique_mult (n : Nat) (hn : 3 <= n) :
    1 + (n - 2) + 1 = n := by sorry
