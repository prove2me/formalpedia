-- Prove2me | Theorems.hex_5c.hex_a1.Thm_SkewTournamentSNFCore_unimod_join_dim
-- name    : SkewTournamentSNFCore.unimod_join_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:04:20.241215+00:00
-- url     : https://prove2.me/theorems/5ca1fdcc-6a9b-558c-9eca-8f7610977783
-- title:
--   Unimod join dim: 20. Unimodular oriented join preserves non-unit factor count: 2r + n2 = (2r + n2)
-- statement:
--   20. Unimodular oriented join preserves non-unit factor count: 2r + n2 = (2r + n2)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SkewTournamentSNFCore.unimod_join_dim` from `src/lean/SkewTournamentSNFCore.lean` (`ARR-2026-2EJ28NFYBT9C698N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Symplectic Smith Normal Forms of Skew-Adjacency Matrices and Tournaments: Odd-Pfaffian Rigidity, Transitive-Module Parity Collapse, and Paley", AIRR.SCIENCE record ARR-2026-2EJ28NFYBT9C698N, https://airr.science/papers/ARR-2026-2EJ28NFYBT9C698N/ â€” src/lean/SkewTournamentSNFCore.lean#L77-L77

theorem SkewTournamentSNFCore.unimod_join_dim (r n2 : Nat) : 2 * r + n2 = r + r + n2 := by sorry
