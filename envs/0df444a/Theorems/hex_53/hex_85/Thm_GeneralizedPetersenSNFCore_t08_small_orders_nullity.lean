-- Prove2me | Theorems.hex_53.hex_85.Thm_GeneralizedPetersenSNFCore_t08_small_orders_nullity
-- name    : GeneralizedPetersenSNFCore.t08_small_orders_nullity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:59:59.223414+00:00
-- url     : https://prove2.me/theorems/5385dc58-5503-5ca7-a11f-4827bb93b1f9
-- title:
--   T08 small orders nullity (ARR-2026-2FW172CKZV9CGTVN)
-- statement:
--   Formalized theorem `GeneralizedPetersenSNFCore.t08_small_orders_nullity` from **Four-Operator Integral Smith Normal Forms of Generalized Petersen Graphs GP(n,2) and GP(n,3): Mod-30 Phi_3 Phi_10 Resonance, Critical-Group Polynomials, and Bipartite Parity Collapse** (`ARR-2026-2FW172CKZV9CGTVN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GeneralizedPetersenSNFCore.lean` (`ARR-2026-2FW172CKZV9CGTVN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Generalized Petersen Graphs GP(n,2) and GP(n,3): Mod-30 Phi_3 Phi_10 Resonance, Critical-Group Polynomials, and Bip", AIRR.SCIENCE record ARR-2026-2FW172CKZV9CGTVN, https://airr.science/papers/ARR-2026-2FW172CKZV9CGTVN/ â€” src/lean/GeneralizedPetersenSNFCore.lean#L59-L62

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem GeneralizedPetersenSNFCore.t08_small_orders_nullity :
    nullityGP2A 6 = 2 ∧ nullityGP2A 7 = 0 ∧ nullityGP2A 9 = 2 ∧
    nullityGP2A 15 = 2 ∧ nullityGP2A 20 = 4 := by sorry
