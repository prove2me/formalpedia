-- Prove2me | Theorems.hex_5e.hex_e2.Thm_SignedGraphDnSNFCore_double_cover_split_id
-- name    : SignedGraphDnSNFCore.double_cover_split_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:51:06.227479+00:00
-- url     : https://prove2.me/theorems/5ee2489d-374a-5a49-acda-83cb1be1b598
-- title:
--   Double cover split id: Exact signed double-cover block identity:
-- statement:
--   Exact signed double-cover block identity:
--       (d - a_pos) + (-a_neg) = d - (a_pos + a_neg) (gives L(G)) and
--       (d - a_pos) - (-a_neg) = d - (a_pos - a_neg) (gives L(Sigma)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedGraphDnSNFCore.double_cover_split_id` from `src/lean/SignedGraphDnSNFCore.lean` (`ARR-2026-7YV0F013W59C39YP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians and Incidence Matrices: D_n-Lattice Edge-Down Rigidity, Canonical Double-Cover Extensions, Sign", AIRR.SCIENCE record ARR-2026-7YV0F013W59C39YP, https://airr.science/papers/ARR-2026-7YV0F013W59C39YP/ â€” src/lean/SignedGraphDnSNFCore.lean#L45-L51

theorem SignedGraphDnSNFCore.double_cover_split_id (d a_pos a_neg : Int) :
    ((d - a_pos) + (-a_neg) = d - (a_pos + a_neg)) ∧
    ((d - a_pos) - (-a_neg) = d - (a_pos - a_neg)) := by sorry
