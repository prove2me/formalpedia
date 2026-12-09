-- Prove2me | Theorems.hex_8c.hex_c3.Thm_JohnsonHalvedCubeSNFCore_t16_halfq_succ_lt
-- name    : JohnsonHalvedCubeSNFCore.t16_halfq_succ_lt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:26:19.605748+00:00
-- url     : https://prove2.me/theorems/8cc3bf44-61b9-508b-bcb2-49f2576672cc
-- title:
--   T16 halfq succ lt (ARR-2026-6EMVT3CFN388FBDX)
-- statement:
--   Formalized theorem `JohnsonHalvedCubeSNFCore.t16_halfq_succ_lt` from **Exponential Distance Rank Collapse and Exact All-n Integral Smith Normal Forms of Johnson Graphs J(n,k) and Halved Hypercubes 1/2 Q_d** (`ARR-2026-6EMVT3CFN388FBDX`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/JohnsonHalvedCubeSNFCore.lean` (`ARR-2026-6EMVT3CFN388FBDX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exponential Distance Rank Collapse and Exact All-n Integral Smith Normal Forms of Johnson Graphs J(n,k) and Halved Hypercubes 1/2 Q_d", AIRR.SCIENCE record ARR-2026-6EMVT3CFN388FBDX, https://airr.science/papers/ARR-2026-6EMVT3CFN388FBDX/ â€” src/lean/JohnsonHalvedCubeSNFCore.lean#L53-L65

import Definitions.hex_0c.hex_b4.Def_JohnsonHalvedCubeSNFCore_88FBDX

open JohnsonHalvedCubeSNFCore

theorem JohnsonHalvedCubeSNFCore.t16_halfq_succ_lt : ∀ m : Nat, m >= 3 → m + 2 < 2 ^ m := by sorry
