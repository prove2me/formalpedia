-- Prove2me | Theorems.hex_be.hex_8c.Thm_SignedGraphDnSNFCore_neg_star_even_div_chain
-- name    : SignedGraphDnSNFCore.neg_star_even_div_chain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:51:36.685663+00:00
-- url     : https://prove2.me/theorems/be8c5158-4e32-5660-8a36-9e6cdbba7c41
-- title:
--   Neg star even div chain: Exact even-n divisibility chain for L(K_n, S_r^-) when n = 2*q:
-- statement:
--   Exact even-n divisibility chain for L(K_n, S_r^-) when n = 2*q:
--       2 | 2*q and (2*q) | r*(2*q - 1 - r)*(2*q).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedGraphDnSNFCore.neg_star_even_div_chain` from `src/lean/SignedGraphDnSNFCore.lean` (`ARR-2026-7YV0F013W59C39YP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians and Incidence Matrices: D_n-Lattice Edge-Down Rigidity, Canonical Double-Cover Extensions, Sign", AIRR.SCIENCE record ARR-2026-7YV0F013W59C39YP, https://airr.science/papers/ARR-2026-7YV0F013W59C39YP/ â€” src/lean/SignedGraphDnSNFCore.lean#L78-L82

theorem SignedGraphDnSNFCore.neg_star_even_div_chain (q r : Nat) :
    (2 ∣ 2 * q) ∧ (2 * q ∣ r * (2 * q - 1 - r) * (2 * q)) := by sorry
