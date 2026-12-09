-- Prove2me | Theorems.hex_4c.hex_77.Thm_SignlessIncidenceSNFCore_bicyclic_odd_det_pos
-- name    : SignlessIncidenceSNFCore.bicyclic_odd_det_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:03:42.556208+00:00
-- url     : https://prove2.me/theorems/4c77fe65-55e3-5914-be0a-e35cc6e6ea3d
-- title:
--   Bicyclic odd det pos: 15. Bicyclic odd-odd bridge determinant positivity:
-- statement:
--   15. Bicyclic odd-odd bridge determinant positivity:
--           4*(a + b + 4*d) >= 24 for a >= 3, b >= 3, d >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignlessIncidenceSNFCore.bicyclic_odd_det_pos` from `src/lean/SignlessIncidenceSNFCore.lean` (`ARR-2026-1YRQESPQRT8YWSG9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Unoriented Incidence Matrices and Signless Laplacians: Turan False-Twin Collapses, Pendant Invariance, and Odd-Cycle Cactus Flowe", AIRR.SCIENCE record ARR-2026-1YRQESPQRT8YWSG9, https://airr.science/papers/ARR-2026-1YRQESPQRT8YWSG9/ â€” src/lean/SignlessIncidenceSNFCore.lean#L85-L88

theorem SignlessIncidenceSNFCore.bicyclic_odd_det_pos (a b d : Nat) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    24 ≤ 4 * (a + b + 4 * d) := by sorry
