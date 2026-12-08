-- Prove2me | Theorems.hex_ab.hex_6e.Thm_SkewTournamentSNFCore_paley_tourn_snf_count
-- name    : SkewTournamentSNFCore.paley_tourn_snf_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:56:10.700483+00:00
-- url     : https://prove2.me/theorems/ab6e4c30-3956-529a-a014-53055cfc5d53
-- title:
--   Paley tourn snf count: 11. Paley tournament PT(q) (q = 4k + 3) SNF factor count: (q+1)/2 + (q-3)/2 + 1 = q
-- statement:
--   11. Paley tournament PT(q) (q = 4k + 3) SNF factor count: (q+1)/2 + (q-3)/2 + 1 = q
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SkewTournamentSNFCore.paley_tourn_snf_count` from `src/lean/SkewTournamentSNFCore.lean` (`ARR-2026-2EJ28NFYBT9C698N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Symplectic Smith Normal Forms of Skew-Adjacency Matrices and Tournaments: Odd-Pfaffian Rigidity, Transitive-Module Parity Collapse, and Paley", AIRR.SCIENCE record ARR-2026-2EJ28NFYBT9C698N, https://airr.science/papers/ARR-2026-2EJ28NFYBT9C698N/ â€” src/lean/SkewTournamentSNFCore.lean#L48-L48

theorem SkewTournamentSNFCore.paley_tourn_snf_count (k : Nat) : (2 * k + 2) + (2 * k) + 1 = 4 * k + 3 := by sorry
