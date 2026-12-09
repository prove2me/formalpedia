-- Prove2me | Theorems.hex_ac.hex_53.Thm_SignlessIncidenceSNFCore_complete_q_dim_sum
-- name    : SignlessIncidenceSNFCore.complete_q_dim_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:02:55.091873+00:00
-- url     : https://prove2.me/theorems/ac534d32-9ed2-5a84-9ca9-8a7c693dc400
-- title:
--   Complete q dim sum: 8. Balanced Turan K_a (m=1, a >= 3) dimension count: 1 + (a - 2) + 1 = a
-- statement:
--   8. Balanced Turan K_a (m=1, a >= 3) dimension count: 1 + (a - 2) + 1 = a.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignlessIncidenceSNFCore.complete_q_dim_sum` from `src/lean/SignlessIncidenceSNFCore.lean` (`ARR-2026-1YRQESPQRT8YWSG9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Unoriented Incidence Matrices and Signless Laplacians: Turan False-Twin Collapses, Pendant Invariance, and Odd-Cycle Cactus Flowe", AIRR.SCIENCE record ARR-2026-1YRQESPQRT8YWSG9, https://airr.science/papers/ARR-2026-1YRQESPQRT8YWSG9/ â€” src/lean/SignlessIncidenceSNFCore.lean#L52-L54

theorem SignlessIncidenceSNFCore.complete_q_dim_sum (a : Nat) (ha : 3 ≤ a) :
    1 + (a - 2) + 1 = a := by sorry
