-- Prove2me | Theorems.hex_9f.hex_1f.Thm_SignedGraphDnSNFCore_signed_double_cover_nullvec
-- name    : SignedGraphDnSNFCore.signed_double_cover_nullvec
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:51:12.765188+00:00
-- url     : https://prove2.me/theorems/9f1fe9b5-8ce3-506e-b478-f4cea755120b
-- title:
--   Signed double cover nullvec: Exact primitive right nullvector check for [[L(G), 0], [-A^-, L(Sigma)]] * (2*1, 1)^T = 0:
-- statement:
--   Exact primitive right nullvector check for [[L(G), 0], [-A^-, L(Sigma)]] * (2*1, 1)^T = 0:
--       on 1_n, A^- * 1 = d_neg * 1 and L(Sigma) * 1 = 2 * d_neg * 1, so (-d_neg) * 2 + (2 * d_neg) * 1 = 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedGraphDnSNFCore.signed_double_cover_nullvec` from `src/lean/SignedGraphDnSNFCore.lean` (`ARR-2026-7YV0F013W59C39YP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians and Incidence Matrices: D_n-Lattice Edge-Down Rigidity, Canonical Double-Cover Extensions, Sign", AIRR.SCIENCE record ARR-2026-7YV0F013W59C39YP, https://airr.science/papers/ARR-2026-7YV0F013W59C39YP/ â€” src/lean/SignedGraphDnSNFCore.lean#L53-L58

theorem SignedGraphDnSNFCore.signed_double_cover_nullvec (d_neg : Int) :
    (-d_neg) * 2 + (2 * d_neg) * 1 = 0 := by sorry
