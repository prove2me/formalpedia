-- Prove2me | Theorems.hex_6d.hex_a1.Thm_TCS500_Atlas_blocked_refutations_have_polynomial_line_count
-- name    : TCS500.Atlas.blocked_refutations_have_polynomial_line_count
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:45:46.423045+00:00
-- url     : https://prove2.me/theorems/6da16434-ff23-54e2-8d44-5a10caa141d8
-- title:
--   Polynomial line count for Atlas blocked-clause refutations
-- statement:
--   Do there exist fixed c,d such that each unsatisfiable explicitly encoded Atlas CNF F has a replayable trace of weakening, resolution and blocked-clause additions with at most poly c d (cnfBytes F).length added clauses? Here the size measure is solely the number of added clauses. Their widths, variable identifiers and encoded sizes are unrestricted. This is the open proof-complexity premise of a sufficient route to the positive TCS0002 target.
-- source:
--   Supporting construction for the positive direction of Atlas TCS-0002, https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/More.lean. For the resolution and blocked-clause proof-system background see https://doi.org/10.4230/LIPIcs.ITCS.2023.101.

import Mathlib
import Definitions.hex_64.hex_80.Def_AtlasCNFRefutationChecker

open AtlasA AtlasCNFRefutation

theorem TCS500.Atlas.blocked_refutations_have_polynomial_line_count :
    ∃ c k : Nat, ∀ F : CNF3, ¬satisfiable F → ∃ T : CNF3,
      T.length ≤ poly c k (cnfBytes F).length ∧ replay F T = true := by sorry
