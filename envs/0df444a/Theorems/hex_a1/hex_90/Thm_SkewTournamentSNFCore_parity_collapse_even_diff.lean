-- Prove2me | Theorems.hex_a1.hex_90.Thm_SkewTournamentSNFCore_parity_collapse_even_diff
-- name    : SkewTournamentSNFCore.parity_collapse_even_diff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:51:45.181383+00:00
-- url     : https://prove2.me/theorems/a19012b1-7850-5a9d-aeec-0dfeae51251e
-- title:
--   Parity collapse even diff: 4. Parity-collapse dimension conservation: N - |O| is always even when O tracks odd parts
-- statement:
--   4. Parity-collapse dimension conservation: N - |O| is always even when O tracks odd parts
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SkewTournamentSNFCore.parity_collapse_even_diff` from `src/lean/SkewTournamentSNFCore.lean` (`ARR-2026-2EJ28NFYBT9C698N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Symplectic Smith Normal Forms of Skew-Adjacency Matrices and Tournaments: Odd-Pfaffian Rigidity, Transitive-Module Parity Collapse, and Paley", AIRR.SCIENCE record ARR-2026-2EJ28NFYBT9C698N, https://airr.science/papers/ARR-2026-2EJ28NFYBT9C698N/ â€” src/lean/SkewTournamentSNFCore.lean#L27-L27

theorem SkewTournamentSNFCore.parity_collapse_even_diff (a b : Nat) : (2 * a + (2 * b + 1) - 1) % 2 = 0 := by sorry
