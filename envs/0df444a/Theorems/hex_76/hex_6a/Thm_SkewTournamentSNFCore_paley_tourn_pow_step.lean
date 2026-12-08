-- Prove2me | Theorems.hex_76.hex_6a.Thm_SkewTournamentSNFCore_paley_tourn_pow_step
-- name    : SkewTournamentSNFCore.paley_tourn_pow_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:58:39.68101+00:00
-- url     : https://prove2.me/theorems/766a110e-efa0-54da-9186-933ac72b08f0
-- title:
--   Paley tourn pow step: 15. Paley tournament adjugate scaling: q * q^(2k) = q^(2k + 1)
-- statement:
--   15. Paley tournament adjugate scaling: q * q^(2k) = q^(2k + 1)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SkewTournamentSNFCore.paley_tourn_pow_step` from `src/lean/SkewTournamentSNFCore.lean` (`ARR-2026-2EJ28NFYBT9C698N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Symplectic Smith Normal Forms of Skew-Adjacency Matrices and Tournaments: Odd-Pfaffian Rigidity, Transitive-Module Parity Collapse, and Paley", AIRR.SCIENCE record ARR-2026-2EJ28NFYBT9C698N, https://airr.science/papers/ARR-2026-2EJ28NFYBT9C698N/ â€” src/lean/SkewTournamentSNFCore.lean#L60-L61

theorem SkewTournamentSNFCore.paley_tourn_pow_step (q k : Nat) : q * q ^ (2 * k) = q ^ (2 * k + 1) := by sorry
