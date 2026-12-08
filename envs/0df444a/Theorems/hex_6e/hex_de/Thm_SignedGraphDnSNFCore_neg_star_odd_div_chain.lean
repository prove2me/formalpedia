-- Prove2me | Theorems.hex_6e.hex_de.Thm_SignedGraphDnSNFCore_neg_star_odd_div_chain
-- name    : SignedGraphDnSNFCore.neg_star_odd_div_chain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:51:42.708618+00:00
-- url     : https://prove2.me/theorems/6ede3d09-4baa-5083-9a29-1e59f1cd7573
-- title:
--   Neg star odd div chain: Exact odd-n divisibility chain for L(K_n, S_r^-): n | 4 * r * (n - 1 - r) * n
-- statement:
--   Exact odd-n divisibility chain for L(K_n, S_r^-): n | 4 * r * (n - 1 - r) * n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedGraphDnSNFCore.neg_star_odd_div_chain` from `src/lean/SignedGraphDnSNFCore.lean` (`ARR-2026-7YV0F013W59C39YP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians and Incidence Matrices: D_n-Lattice Edge-Down Rigidity, Canonical Double-Cover Extensions, Sign", AIRR.SCIENCE record ARR-2026-7YV0F013W59C39YP, https://airr.science/papers/ARR-2026-7YV0F013W59C39YP/ â€” src/lean/SignedGraphDnSNFCore.lean#L84-L87

theorem SignedGraphDnSNFCore.neg_star_odd_div_chain (n r : Nat) :
    n ∣ 4 * r * (n - 1 - r) * n := by sorry
