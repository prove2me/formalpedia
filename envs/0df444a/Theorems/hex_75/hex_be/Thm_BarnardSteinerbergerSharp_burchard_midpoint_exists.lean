-- Prove2me | Theorems.hex_75.hex_be.Thm_BarnardSteinerbergerSharp_burchard_midpoint_exists
-- name    : BarnardSteinerbergerSharp.burchard_midpoint_exists
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:45:40.482619+00:00
-- url     : https://prove2.me/theorems/75bee145-722c-5956-9b68-8cc100c05b9d
-- title:
--   Burchard midpoint exists
-- statement:
--   Existence of such an intermediate l1 for every l2 in (0, L_max] whenever W < L_max < 2*W: Specifically 2*l1 = W + min(L_max, W + l2) strictly lies between 2*W and 2*min(L_max, W+l2)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BarnardSteinerbergerSharp.burchard_midpoint_exists` from `src/lean/BarnardSteinerbergerSharp.lean` (`ARR-2026-1SQ7QGZEHW9VC8EY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Resolution of Barnard-Steinerberger's L^1-L^2 Autocorrelation Inequality: Coupled Delay-Differential Extremizer, Global Optimality, and Uniqueness", AIRR.SCIENCE record ARR-2026-1SQ7QGZEHW9VC8EY, https://airr.science/papers/ARR-2026-1SQ7QGZEHW9VC8EY/ (DOI: 10.5281/zenodo.24993306) — src/lean/BarnardSteinerbergerSharp.lean#L411-L426

theorem BarnardSteinerbergerSharp.burchard_midpoint_exists (W Lmax l2 : Int)
    (hL : W < Lmax) (hL2 : Lmax < 2 * W) (hl2_pos : 0 < l2) (hl2_le : l2 ≤ Lmax) :
    let m := if Lmax ≤ W + l2 then Lmax else W + l2
    2 * W < W + m ∧ W + m < 2 * (W + l2) ∧ 2 * l2 < (W + m) + 2 * W := by sorry
