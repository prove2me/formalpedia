-- Prove2me | Theorems.hex_b1.hex_6a.Thm_SkewTournamentSNFCore_skew_conf_snf_count
-- name    : SkewTournamentSNFCore.skew_conf_snf_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:56:00.317601+00:00
-- url     : https://prove2.me/theorems/b16ac813-8986-5b62-aaee-9a5cf35bf66f
-- title:
--   Skew conf snf count: 10. Skew-conference SNF factor count: (q + 1)/2 + (q + 1)/2 = q + 1 for q = 4k + 3
-- statement:
--   10. Skew-conference SNF factor count: (q + 1)/2 + (q + 1)/2 = q + 1 for q = 4k + 3
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SkewTournamentSNFCore.skew_conf_snf_count` from `src/lean/SkewTournamentSNFCore.lean` (`ARR-2026-2EJ28NFYBT9C698N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Symplectic Smith Normal Forms of Skew-Adjacency Matrices and Tournaments: Odd-Pfaffian Rigidity, Transitive-Module Parity Collapse, and Paley", AIRR.SCIENCE record ARR-2026-2EJ28NFYBT9C698N, https://airr.science/papers/ARR-2026-2EJ28NFYBT9C698N/ â€” src/lean/SkewTournamentSNFCore.lean#L45-L45

theorem SkewTournamentSNFCore.skew_conf_snf_count (k : Nat) : (2 * k + 2) + (2 * k + 2) = 4 * k + 4 := by sorry
