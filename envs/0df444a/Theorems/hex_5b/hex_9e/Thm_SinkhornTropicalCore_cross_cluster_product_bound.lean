-- Prove2me | Theorems.hex_5b.hex_9e.Thm_SinkhornTropicalCore_cross_cluster_product_bound
-- name    : SinkhornTropicalCore.cross_cluster_product_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:06:21.514935+00:00
-- url     : https://prove2.me/theorems/5b9e3819-a6de-5ab4-9c4e-ecfaf80e670f
-- title:
--   Cross cluster product bound: Theorem 14 (Exact Off-Diagonal Cross-Cluster Conductance Bound):
-- statement:
--   Theorem 14 (Exact Off-Diagonal Cross-Cluster Conductance Bound):
--       For any three nonnegative quantities `p_ik, p_jk ≤ a` (`a > 0`) where at least one
--       satisfies `≤ r`, their product satisfies `p_ik * p_jk ≤ a * r` (the core step of
--       Theorem 4.1's Courant-Fischer upper bound across level-`(ℓ-1)` supernodes).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SinkhornTropicalCore.cross_cluster_product_bound` from `src/lean/SinkhornTropicalCore.lean` (`ARR-2026-15YWB6H0GB91CR4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport", AIRR.SCIENCE record ARR-2026-15YWB6H0GB91CR4Z, https://airr.science/papers/ARR-2026-15YWB6H0GB91CR4Z/ (DOI: 10.5281/zenodo.24641746) — src/lean/SinkhornTropicalCore.lean#L433-L448

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem SinkhornTropicalCore.cross_cluster_product_bound (p_ik p_jk a r : Int)
    (hp1 : 0 ≤ p_ik) (hp2 : 0 ≤ p_jk) (ha1 : p_ik ≤ a) (ha2 : p_jk ≤ a)
    (hr : p_ik ≤ r ∨ p_jk ≤ r) :
    p_ik * p_jk ≤ a * r := by sorry
