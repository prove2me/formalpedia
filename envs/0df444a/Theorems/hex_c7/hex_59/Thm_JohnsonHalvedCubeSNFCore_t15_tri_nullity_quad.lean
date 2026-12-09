-- Prove2me | Theorems.hex_c7.hex_59.Thm_JohnsonHalvedCubeSNFCore_t15_tri_nullity_quad
-- name    : JohnsonHalvedCubeSNFCore.t15_tri_nullity_quad
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:26:13.594475+00:00
-- url     : https://prove2.me/theorems/c759826b-1492-5007-867b-6bffbb23ae37
-- title:
--   T15 tri nullity quad (ARR-2026-6EMVT3CFN388FBDX)
-- statement:
--   Formalized theorem `JohnsonHalvedCubeSNFCore.t15_tri_nullity_quad` from **Exponential Distance Rank Collapse and Exact All-n Integral Smith Normal Forms of Johnson Graphs J(n,k) and Halved Hypercubes 1/2 Q_d** (`ARR-2026-6EMVT3CFN388FBDX`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/JohnsonHalvedCubeSNFCore.lean` (`ARR-2026-6EMVT3CFN388FBDX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exponential Distance Rank Collapse and Exact All-n Integral Smith Normal Forms of Johnson Graphs J(n,k) and Halved Hypercubes 1/2 Q_d", AIRR.SCIENCE record ARR-2026-6EMVT3CFN388FBDX, https://airr.science/papers/ARR-2026-6EMVT3CFN388FBDX/ â€” src/lean/JohnsonHalvedCubeSNFCore.lean#L46-L51

import Definitions.hex_0c.hex_b4.Def_JohnsonHalvedCubeSNFCore_88FBDX

open JohnsonHalvedCubeSNFCore

theorem JohnsonHalvedCubeSNFCore.t15_tri_nullity_quad (n : Nat) (hn : n >= 3) :
    n * (n - 1) = (n - 3) * n + 2 * n := by sorry
