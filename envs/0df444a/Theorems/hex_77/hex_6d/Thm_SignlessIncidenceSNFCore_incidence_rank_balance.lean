-- Prove2me | Theorems.hex_77.hex_6d.Thm_SignlessIncidenceSNFCore_incidence_rank_balance
-- name    : SignlessIncidenceSNFCore.incidence_rank_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:02:13.925194+00:00
-- url     : https://prove2.me/theorems/776d9391-2e75-531b-a143-d44f3a25b20a
-- title:
--   Incidence rank balance: 1. Rank-nullity balance for unoriented incidence matrix B(G):
-- statement:
--   1. Rank-nullity balance for unoriented incidence matrix B(G):
--          n - c_b + c_b = n (since m >= n - c_b when components are checked separately).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignlessIncidenceSNFCore.incidence_rank_balance` from `src/lean/SignlessIncidenceSNFCore.lean` (`ARR-2026-1YRQESPQRT8YWSG9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Unoriented Incidence Matrices and Signless Laplacians: Turan False-Twin Collapses, Pendant Invariance, and Odd-Cycle Cactus Flowe", AIRR.SCIENCE record ARR-2026-1YRQESPQRT8YWSG9, https://airr.science/papers/ARR-2026-1YRQESPQRT8YWSG9/ â€” src/lean/SignlessIncidenceSNFCore.lean#L11-L14

theorem SignlessIncidenceSNFCore.incidence_rank_balance (n cb co : Nat) (h : cb + co ≤ n) :
    (n - cb - co) + co + cb = n := by sorry
