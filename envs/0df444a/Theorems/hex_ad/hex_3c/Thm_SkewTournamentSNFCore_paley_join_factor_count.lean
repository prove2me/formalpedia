-- Prove2me | Theorems.hex_ad.hex_3c.Thm_SkewTournamentSNFCore_paley_join_factor_count
-- name    : SkewTournamentSNFCore.paley_join_factor_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:01:15.744956+00:00
-- url     : https://prove2.me/theorems/ad3ceb7d-c895-542e-bc91-5fba5bb2b5cd
-- title:
--   Paley join factor count: 17. Paley oriented join factor count: (q1+q2+2)/2 + (q1-3)/2 + (q2-3)/2 + 2 = q1 + q2
-- statement:
--   17. Paley oriented join factor count: (q1+q2+2)/2 + (q1-3)/2 + (q2-3)/2 + 2 = q1 + q2
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SkewTournamentSNFCore.paley_join_factor_count` from `src/lean/SkewTournamentSNFCore.lean` (`ARR-2026-2EJ28NFYBT9C698N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Symplectic Smith Normal Forms of Skew-Adjacency Matrices and Tournaments: Odd-Pfaffian Rigidity, Transitive-Module Parity Collapse, and Paley", AIRR.SCIENCE record ARR-2026-2EJ28NFYBT9C698N, https://airr.science/papers/ARR-2026-2EJ28NFYBT9C698N/ â€” src/lean/SkewTournamentSNFCore.lean#L67-L68

theorem SkewTournamentSNFCore.paley_join_factor_count (a b : Nat) :
    (2 * a + 2 * b + 4) + (2 * a) + (2 * b) + 2 = (4 * a + 3) + (4 * b + 3) := by sorry
