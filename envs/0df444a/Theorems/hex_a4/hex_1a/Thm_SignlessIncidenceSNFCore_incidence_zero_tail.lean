-- Prove2me | Theorems.hex_a4.hex_1a.Thm_SignlessIncidenceSNFCore_incidence_zero_tail
-- name    : SignlessIncidenceSNFCore.incidence_zero_tail
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:02:19.834832+00:00
-- url     : https://prove2.me/theorems/a41af85f-218a-57ae-a234-a1feda04833a
-- title:
--   Incidence zero tail: 2. Rectangular SNF zero-count identity when m >= n - cb:
-- statement:
--   2. Rectangular SNF zero-count identity when m >= n - cb:
--          (n - cb) + (min_mn - (n - cb)) = min_mn.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignlessIncidenceSNFCore.incidence_zero_tail` from `src/lean/SignlessIncidenceSNFCore.lean` (`ARR-2026-1YRQESPQRT8YWSG9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Unoriented Incidence Matrices and Signless Laplacians: Turan False-Twin Collapses, Pendant Invariance, and Odd-Cycle Cactus Flowe", AIRR.SCIENCE record ARR-2026-1YRQESPQRT8YWSG9, https://airr.science/papers/ARR-2026-1YRQESPQRT8YWSG9/ â€” src/lean/SignlessIncidenceSNFCore.lean#L16-L19

theorem SignlessIncidenceSNFCore.incidence_zero_tail (min_mn r : Nat) (h : r ≤ min_mn) :
    r + (min_mn - r) = min_mn := by sorry
