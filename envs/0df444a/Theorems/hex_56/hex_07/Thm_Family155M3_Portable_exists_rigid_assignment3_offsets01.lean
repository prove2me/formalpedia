-- Prove2me | Theorems.hex_56.hex_07.Thm_Family155M3_Portable_exists_rigid_assignment3_offsets01
-- name    : Family155M3.Portable.exists_rigid_assignment3_offsets01
-- status  : Open
-- author  : @queelius
-- created : 2026-12-05T10:28:39.897552+00:00
-- url     : https://prove2.me/theorems/5607754d-3508-5ea9-863a-ee18112cdd9e
-- title:
--   Offsets in $\{0,1\}^3$
-- statement:
--   Find lifts whose three offset coordinates are all 0 or 1. The witness would also settle the headline positively. A disproof excludes only this offset alphabet.
-- source:
--   https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Geometry/PeriodicTiling/ResidueTransversal.lean#L158 (bound at m=3 adapted from the m=64 Lean statement).

import Definitions.hex_24.hex_85.Def_Family155M3_ResidueTransversal

namespace Family155M3.Portable

theorem exists_rigid_assignment3_offsets01 :
    ∃ ω : LiftAssignment 3, (∀ v i, 0 ≤ signed (ω v) i ∧ signed (ω v) i ≤ 1) ∧
      ∀ d : Lattice 3, Requested 3 d →
        ∃ u v : Residue3 3, u ≠ 0 ∧ v ≠ 0 ∧
          representative 3 ω v - representative 3 ω u = d := by
  sorry

end Family155M3.Portable
