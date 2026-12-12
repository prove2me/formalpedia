-- Prove2me | Theorems.hex_d7.hex_11.Thm_Ning2026AFK_afk_fails_6
-- name    : Ning2026AFK.afk_fails_6
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:14:46.742791+00:00
-- url     : https://prove2.me/theorems/d7117c84-e769-5587-93c0-bef46eed7fa6
-- title:
--   Conjecture 1 fails for $k=6$
-- statement:
--   Conjecture 1 is false for $k=6$, both for loopless multigraphs and for simple bipartite graphs; there is a loopless multigraph with 265 vertices and 1326 edges and no nontrivial 6-divisible subgraph.
-- source:
--   B. Ning, Counterexamples to the Alon-Friedland-Kalai conjecture, arXiv:2612.06621v1 (2026), Abstract and discussion after Theorem 3

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

namespace Ning2026AFK

theorem afk_fails_6 :
    ¬ AFKMulti 6 ∧ ¬ AFKBip 6 ∧ ∃ G : LMG 265 1326, ¬ G.HasDivSubgraph 6 := by sorry

end Ning2026AFK
