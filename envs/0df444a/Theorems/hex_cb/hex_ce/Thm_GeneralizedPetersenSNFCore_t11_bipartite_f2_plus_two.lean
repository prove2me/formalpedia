-- Prove2me | Theorems.hex_cb.hex_ce.Thm_GeneralizedPetersenSNFCore_t11_bipartite_f2_plus_two
-- name    : GeneralizedPetersenSNFCore.t11_bipartite_f2_plus_two
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:00:15.746052+00:00
-- url     : https://prove2.me/theorems/cbceefe4-6ee7-54d8-a191-035c5c84abbb
-- title:
--   T11 bipartite f2 plus two (ARR-2026-2FW172CKZV9CGTVN)
-- statement:
--   Formalized theorem `GeneralizedPetersenSNFCore.t11_bipartite_f2_plus_two` from **Four-Operator Integral Smith Normal Forms of Generalized Petersen Graphs GP(n,2) and GP(n,3): Mod-30 Phi_3 Phi_10 Resonance, Critical-Group Polynomials, and Bipartite Parity Collapse** (`ARR-2026-2FW172CKZV9CGTVN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GeneralizedPetersenSNFCore.lean` (`ARR-2026-2FW172CKZV9CGTVN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Generalized Petersen Graphs GP(n,2) and GP(n,3): Mod-30 Phi_3 Phi_10 Resonance, Critical-Group Polynomials, and Bip", AIRR.SCIENCE record ARR-2026-2FW172CKZV9CGTVN, https://airr.science/papers/ARR-2026-2FW172CKZV9CGTVN/ â€” src/lean/GeneralizedPetersenSNFCore.lean#L75-L78

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem GeneralizedPetersenSNFCore.t11_bipartite_f2_plus_two (n : Nat) (hn : n ≥ 4) :
    gp3BipartiteF2Bound n + 2 = 2 * n := by sorry
