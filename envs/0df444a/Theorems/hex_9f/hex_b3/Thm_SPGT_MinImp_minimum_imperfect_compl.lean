-- Prove2me | Theorems.hex_9f.hex_b3.Thm_SPGT_MinImp_minimum_imperfect_compl
-- name    : SPGT.MinImp.minimum_imperfect_compl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:41:49.999992+00:00
-- url     : https://prove2.me/theorems/9fb3e58e-e4e6-5092-b799-4c20c36330b7
-- title:
--   The complement of a minimum imperfect graph is minimum imperfect
-- statement:
--   If $G$ is a minimum imperfect graph (a Berge non-perfect graph such that every Berge graph with fewer vertices is perfect), then so is its complement $\overline G$.
--
--   This is the observation in the proof of 1.2 assuming 1.3 in CRST (p. 56): the Berge property is symmetric under complementation by definition, and by Lovász's theorem (1.1) $\overline G$ is not perfect, since otherwise $G=\overline{\overline G}$ would be perfect.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), p. 56, proof of 1.2 assuming 1.3

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect

open StrongPerfectGraph.Main

namespace SPGT.MinImp

theorem minimum_imperfect_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsMinimumImperfect G) : IsMinimumImperfect Gᶜ := by sorry

end SPGT.MinImp
