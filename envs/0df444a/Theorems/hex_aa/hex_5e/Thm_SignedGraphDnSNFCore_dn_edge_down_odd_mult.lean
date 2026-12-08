-- Prove2me | Theorems.hex_aa.hex_5e.Thm_SignedGraphDnSNFCore_dn_edge_down_odd_mult
-- name    : SignedGraphDnSNFCore.dn_edge_down_odd_mult
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:50:42.554814+00:00
-- url     : https://prove2.me/theorems/aa5e06a2-20c0-549a-a685-8fc39a6ec501
-- title:
--   Dn edge down odd mult: Exact multiplicity balance for D_n-Cartan edge-down Laplacian B^T B on odd n >= 3:
-- statement:
--   Exact multiplicity balance for D_n-Cartan edge-down Laplacian B^T B on odd n >= 3:
--       (n - 1) + 1 + (m - n) = m for m >= n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedGraphDnSNFCore.dn_edge_down_odd_mult` from `src/lean/SignedGraphDnSNFCore.lean` (`ARR-2026-7YV0F013W59C39YP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians and Incidence Matrices: D_n-Lattice Edge-Down Rigidity, Canonical Double-Cover Extensions, Sign", AIRR.SCIENCE record ARR-2026-7YV0F013W59C39YP, https://airr.science/papers/ARR-2026-7YV0F013W59C39YP/ â€” src/lean/SignedGraphDnSNFCore.lean#L23-L27

theorem SignedGraphDnSNFCore.dn_edge_down_odd_mult (n m : Nat) (hn : 3 <= n) (hm : n <= m) :
    (n - 1) + 1 + (m - n) = m := by sorry
