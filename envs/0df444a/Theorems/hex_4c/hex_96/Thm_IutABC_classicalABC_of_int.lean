-- Prove2me | Theorems.hex_4c.hex_96.Thm_IutABC_classicalABC_of_int
-- name    : IutABC.classicalABC_of_int
-- status  : Proved
-- author  : @LG
-- created : 2026-12-11T01:49:06.782479+00:00
-- url     : https://prove2.me/theorems/4c969466-b7fd-538e-a682-37388acc2d64
-- title:
--   The Z form of ABC implies the N form
-- statement:
--   The symmetric ABC conjecture over Z implies the classical form over N (apply it to (a,b,-c)). One direction of the equivalence, proved in the source.
-- source:
--   https://github.com/lana-agents/iut/blob/a6f2bedbcec772a606d3d902039cd6e7cba76b15/Iut/MainTheorem.lean

import Mathlib
import Definitions.hex_0c.hex_f1.Def_ABC_Statements

namespace IutABC
theorem classicalABC_of_int (h : ClassicalABCInt) : ClassicalABC := by sorry
end IutABC
