-- Prove2me | Theorems.hex_a5.hex_aa.Thm_SkewTournamentSNFCore_paley_join_order_even
-- name    : SkewTournamentSNFCore.paley_join_order_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:59:39.490319+00:00
-- url     : https://prove2.me/theorems/a5aa1990-0b7e-56da-a923-119515321363
-- title:
--   Paley join order even: 16. Paley oriented join PT(q1) -> PT(q2) order: (4a+3) + (4b+3) = 4(a+b) + 6 (even)
-- statement:
--   16. Paley oriented join PT(q1) -> PT(q2) order: (4a+3) + (4b+3) = 4(a+b) + 6 (even)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SkewTournamentSNFCore.paley_join_order_even` from `src/lean/SkewTournamentSNFCore.lean` (`ARR-2026-2EJ28NFYBT9C698N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Symplectic Smith Normal Forms of Skew-Adjacency Matrices and Tournaments: Odd-Pfaffian Rigidity, Transitive-Module Parity Collapse, and Paley", AIRR.SCIENCE record ARR-2026-2EJ28NFYBT9C698N, https://airr.science/papers/ARR-2026-2EJ28NFYBT9C698N/ â€” src/lean/SkewTournamentSNFCore.lean#L64-L64

theorem SkewTournamentSNFCore.paley_join_order_even (a b : Nat) : ((4 * a + 3) + (4 * b + 3)) % 2 = 0 := by sorry
